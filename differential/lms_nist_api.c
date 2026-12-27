/* SPDX-License-Identifier: MIT */
/*
 * The NIST signature API over cisco/hash-sigs (see api.h), so that Assay's differential
 * driver can run it beside the Lean model (scripts/Differential.lean):
 *
 * - randombytes is the stream SHA-256(seed || u32str(0)) || SHA-256(seed || u32str(1)) of
 *   the 48-byte seed;
 * - crypto_sign_keypair is hss_generate_private_key, drawing the 48 bytes SEED || I of the
 *   top level; the secret key is the implementation's private key (the 8-byte count, the
 *   compressed parameter set, SEED || I);
 * - crypto_sign draws 8 bytes, takes them big-endian modulo the number of signatures of the
 *   key as the count, loads the private key at that count (hss_load_private_key) and signs
 *   (hss_generate_signature), so that every leaf of every level can be exercised; the signed
 *   message is the message followed by the signature;
 * - crypto_sign_open takes the last signature-size bytes as the signature and verifies the
 *   rest as the message (hss_validate_signature).
 */

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "api.h"
#include "common_defs.h"
#include "hash.h"
#include "hss.h"
#include "lm_common.h"

static const param_set_t lm_types[] = {HSS_LM};
static const param_set_t ots_types[] = {HSS_OTS};
#define LEVELS ((unsigned)(sizeof lm_types / sizeof lm_types[0]))

static unsigned char stream[64];
static size_t stream_pos;

void randombytes_init(unsigned char *entropy_input, unsigned char *personalization_string,
                      int security_strength) {
  (void)personalization_string;
  (void)security_strength;
  unsigned char block[48 + 4];
  memcpy(block, entropy_input, 48);
  for (unsigned i = 0; i < 2; i++) {
    block[48] = 0;
    block[49] = 0;
    block[50] = 0;
    block[51] = (unsigned char)i;
    hss_hash(stream + 32 * i, HASH_SHA256, block, sizeof block);
  }
  stream_pos = 0;
}

static bool randombytes(void *out, size_t len) {
  if (len > sizeof stream - stream_pos) return false;
  memcpy(out, stream + stream_pos, len);
  stream_pos += len;
  return true;
}

size_t assay_hss_public_key_len(void) {
  return hss_get_public_key_len(LEVELS, lm_types, ots_types);
}

size_t assay_hss_private_key_len(void) {
  return hss_get_private_key_len(LEVELS, lm_types, ots_types);
}

size_t assay_hss_signature_len(void) {
  return hss_get_signature_len(LEVELS, lm_types, ots_types);
}

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk) {
  return hss_generate_private_key(randombytes, LEVELS, lm_types, ots_types, NULL, sk, pk,
                                  assay_hss_public_key_len(), NULL, 0, NULL)
             ? 0
             : -1;
}

int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk) {
  /* The number of signatures of the key is 2^(sum of the heights), at most 2^64. */
  unsigned total_height = 0;
  for (unsigned i = 0; i < LEVELS; i++) {
    unsigned hash, n, height;
    if (!lm_look_up_parameter_set(lm_types[i], &hash, &n, &height)) return -1;
    total_height += height;
  }
  unsigned char draw[8];
  if (!randombytes(draw, sizeof draw)) return -1;
  uint64_t count = 0;
  for (unsigned i = 0; i < 8; i++) count = count << 8 | draw[i];
  if (total_height < 64) count &= ((uint64_t)1 << total_height) - 1;

  size_t key_len = assay_hss_private_key_len();
  unsigned char key[HSS_MAX_PRIVATE_KEY_LEN];
  if (key_len > sizeof key) return -1;
  memcpy(key, sk, key_len);
  for (unsigned i = 0; i < 8; i++) key[i] = (unsigned char)(count >> (8 * (7 - i)));

  struct hss_working_key *w = hss_load_private_key(NULL, key, 0, NULL, 0, NULL);
  if (w == NULL) return -1;
  size_t sig_len = assay_hss_signature_len();
  memmove(sm, m, mlen);
  bool ok = hss_generate_signature(w, NULL, key, sm, mlen, sm + mlen, sig_len, NULL);
  hss_free_working_key(w);
  if (!ok) return -1;
  *smlen = mlen + sig_len;
  return 0;
}

int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk) {
  size_t sig_len = assay_hss_signature_len();
  if (smlen < sig_len) return -1;
  unsigned long long n = smlen - sig_len;
  if (!hss_validate_signature(pk, sm, n, sm + n, sig_len, NULL)) return -1;
  memmove(m, sm, n);
  *mlen = n;
  return 0;
}
