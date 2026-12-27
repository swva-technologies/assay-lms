/* SPDX-License-Identifier: MIT */
/*
 * The NIST signature API over cisco/hash-sigs (an implementation of RFC 8554 HSS), for
 * Assay's differential driver, at the HSS configuration given at compile time: HSS_LM and
 * HSS_OTS, the comma-separated LMS and LM-OTS type codes of the levels from the top.
 */

#ifndef ASSAY_LMS_API_H
#define ASSAY_LMS_API_H

#include <stddef.h>

size_t assay_hss_public_key_len(void);
size_t assay_hss_private_key_len(void);
size_t assay_hss_signature_len(void);

#define CRYPTO_PUBLICKEYBYTES assay_hss_public_key_len()
#define CRYPTO_SECRETKEYBYTES assay_hss_private_key_len()
#define CRYPTO_BYTES assay_hss_signature_len()

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk);
int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk);
int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk);
void randombytes_init(unsigned char *entropy_input, unsigned char *personalization_string,
                      int security_strength);

#endif
