#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Fetch the official LMS/HSS test vectors into kat/ (data only), each file checked against its
# SHA-256:
#   * the NIST ACVP LMS vector sets, at a pinned commit of github.com/usnistgov/ACVP-Server;
#   * the text of RFC 8554 and RFC 9858 from www.rfc-editor.org, whose test cases
#     scripts/extract_rfc_vectors.py turns into vector sets in ACVP's JSON layout.
set -euo pipefail

ACVP_COMMIT="c719d09ba78c58c8a2083f0967c23fafb2e088bc"
ACVP_BASE="https://raw.githubusercontent.com/usnistgov/ACVP-Server/$ACVP_COMMIT/gen-val/json-files"
RFC_BASE="https://www.rfc-editor.org/rfc"

# vector set, SHA-256 of its internalProjection.json
ACVP_FILES=(
  "LMS-keyGen-1.0 41dd7cbb0d300282b57cfc3f3eeb9a4709feb6a17fa60f21713d5609531aefeb"
  "LMS-sigGen-1.0 32c6d19ce7af41eac61f2cb005c63a2eaaf5bbed2d6942954e23cece4bc2cbdc"
  "LMS-sigGen-SP800-208 10c3cd4be12a8cf58bf4c3e2cf63b61b88688e7e7a9892eda01373538227968e"
  "LMS-sigVer-1.0 298bf08f3dab576483b731dc58a4feab18b93e1e741bc6192133285962cf77dd"
  "LMS-sigVer-SP800-208 015bb30cb60d4fb24bc69d0cb074965c5fd10d1c70b01d09a5914d4947e2dedf"
)

# RFC number, SHA-256 of its text
RFC_FILES=(
  "8554 d5bfdbd457dfe7bc5f67cc1f62482999c2f55bf8033f2af56da323f2ffc2c055"
  "9858 87562eee1657467b218c448c608e4605aa1149583e4f2fbf6f3fedfbd000360d"
)

# Download $1 to $2 unless $2 already has SHA-256 $3; refuse a download with another hash.
fetch() {
  local url="$1" out="$2" sum="$3"
  if [ -f "$out" ] && echo "$sum  $out" | sha256sum -c --quiet - 2>/dev/null; then
    return
  fi
  mkdir -p "$(dirname "$out")"
  curl -fsSL --retry 4 -o "$out.tmp" "$url"
  if ! echo "$sum  $out.tmp" | sha256sum -c --quiet -; then
    echo "error: $url does not match its SHA-256" >&2
    rm -f "$out.tmp"
    exit 1
  fi
  mv "$out.tmp" "$out"
}

for entry in "${ACVP_FILES[@]}"; do
  read -r name sum <<< "$entry"
  fetch "$ACVP_BASE/$name/internalProjection.json" "kat/$name/internalProjection.json" "$sum"
done

for entry in "${RFC_FILES[@]}"; do
  read -r number sum <<< "$entry"
  fetch "$RFC_BASE/rfc$number.txt" "kat/rfc/rfc$number.txt" "$sum"
  mkdir -p "kat/HSS-RFC$number"
  python3 -I scripts/extract_rfc_vectors.py "kat/rfc/rfc$number.txt" "$number" \
    "kat/HSS-RFC$number/internalProjection.json"
done
echo "vectors in kat/: ACVP-Server $ACVP_COMMIT, RFC 8554 and RFC 9858"
