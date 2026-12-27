#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Fetch cisco/hash-sigs (an implementation of RFC 8554 HSS) at a pinned commit into
# .lake/reference/src, and build, per HSS configuration of scripts/Differential.lean,
# Assay's driver of the NIST signature API (differential/nist_sign_driver.c of the
# pinned Assay) over differential/lms_nist_api.c, under AddressSanitizer and UBSan, as
# .lake/reference/<name>. `lake exe diff` runs them. The implementation hashes with
# OpenSSL's SHA-256 (libcrypto).
#
# Usage (from the repository root): scripts/build_reference.sh
set -euo pipefail

REPO="https://github.com/cisco/hash-sigs"
COMMIT="77688282cbfc0070f5355efeae8d2ea2f57b9168"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/.lake/reference"
SRC="$OUT/src"
DRIVER="$ROOT/.lake/packages/assay/differential/nist_sign_driver.c"
CC="${CC:-cc}"
FLAGS=(-O1 -g -std=c99 -fsanitize=address,undefined -fno-sanitize-recover=all
  -fno-omit-frame-pointer -Wno-deprecated-declarations)

[ -f "$DRIVER" ] || { echo "missing $DRIVER: run lake build first" >&2; exit 1; }

if ! { [ -d "$SRC/.git" ] && [ "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" ]; }; then
  rm -rf "$SRC"
  mkdir -p "$SRC"
  git -C "$SRC" init -q
  git -C "$SRC" remote add origin "$REPO"
  git -C "$SRC" fetch -q --depth 1 origin "$COMMIT"
  git -C "$SRC" checkout -q FETCH_HEAD
fi

# The single-threaded library of the implementation's Makefile (hss_lib.a).
LIB=(hss.c hss_alloc.c hss_aux.c hss_common.c hss_compute.c hss_generate.c hss_keygen.c
  hss_param.c hss_reserve.c hss_sign.c hss_sign_inc.c hss_thread_single.c hss_verify.c
  hss_verify_inc.c hss_derive.c hss_zeroize.c lm_common.c lm_ots_common.c lm_ots_sign.c
  lm_ots_verify.c lm_verify.c endian.c hash.c sha256.c)

# name:LMS type codes:LM-OTS type codes, the levels from the top (H5 = 5, H10 = 6;
# W1 = 1, W2 = 2, W4 = 3, W8 = 4), as scripts/Differential.lean lists them.
for config in HSS-H5W1:5:1 HSS-H5W8:5:4 HSS-H10W2:6:2 HSS-H5W8-H5W8:5,5:4,4 \
    HSS-H10W4-H5W8:6,5:3,4 HSS-H5W2-H5W4-H5W1:5,5,5:2,3,1 \
    HSS-8xH5W1:5,5,5,5,5,5,5,5:1,1,1,1,1,1,1,1; do
  IFS=: read -r name lm ots <<< "$config"
  "$CC" "${FLAGS[@]}" -DHSS_LM="$lm" -DHSS_OTS="$ots" -I"$ROOT/differential" -I"$SRC" \
    -o "$OUT/$name" "$DRIVER" "$ROOT/differential/lms_nist_api.c" "${LIB[@]/#/$SRC/}" -lcrypto
  echo "built $OUT/$name"
done
