# Plan

## Target

| Item | Value |
|------|-------|
| Specification | RFC 8554 (April 2019): LM-OTS, LMS, HSS with SHA-256; RFC 9858 (October 2025): the SHA-256/192, SHAKE256/256 and SHAKE256/192 parameter sets; NIST SP 800-208 (October 2020), which approves both |
| Test vectors | RFC 8554 Appendix F (two HSS test cases, `L = 2`; the second with the private keys), RFC 9858 Appendix A (four test cases with private keys); NIST ACVP-Server commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc` (release v1.1.0.44, 2026-12-01): `LMS-keyGen-1.0`, `LMS-sigGen-1.0`, `LMS-sigVer-1.0`, `LMS-sigGen-SP800-208`, `LMS-sigVer-SP800-208` |
| Reference implementation | github.com/cisco/hash-sigs at commit `77688282cbfc0070f5355efeae8d2ea2f57b9168` (2026-11-02), whose randomizer derivation the RFC vectors follow; it implements the SHA-256 types with 32-byte hashes only |

`scripts/fetch_vectors.sh` fetches the ACVP files and the RFC texts, each checked by SHA-256,
and `scripts/extract_rfc_vectors.py` turns the RFC test cases into ACVP's JSON layout.

## Reuse

The hashes are VCVio's SHA-256 and SHAKE256 (`VCVio.Algorithms.Sha2`, `VCVio.Algorithms.Keccak`)
and the Winternitz chain is VCVio's `VCVio.Algorithms.IndexedChain.chain`, whose composition
lemma `chain_add` is what LM-OTS correctness needs. VCVio's checksum incomparability
(`VCVio.Algorithms.ComplementaryChecksum`) is the combinatorial core of LM-OTS
unforgeability. VCVio's SLH-DSA (`HashSig.SLHDSA`) uses WOTS+ with bitmasks and is not reused:
LM-OTS hashes `I || q || i || j || tmp` with no masks. VCVio's generalized XMSS
(`HashSig.GXMSS`: a tweakable hash, an incomparable encoding, a keyed function deriving the
secrets) does fit LMS, and its PRF-derived unforgeability bound is LMS's security theorem.

## The scheme contract

A scheme joins Assay when this repository has (Assay `docs/DEVELOPMENT.md` § 4.5):

| # | Item | Status |
|---|------|--------|
| 1 | A pinned target (above) | done |
| 2 | The pinned chain: Assay at a commit, `lean-toolchain` equal to Assay's | done |
| 3 | Parameter sets as data, sizes proved equal to the specification's tables | done (`OtsType.table`, `LmsType.table`) |
| 4 | Executable key generation, signing and verification on byte arrays | done (`LMS/Ots.lean`, `LMS/Tree.lean`, `LMS/Hss.lean`) |
| 5 | All official vectors reproduced (here RFC test cases and ACVP vector sets, through `Assay.Kat.Acvp`) | done: 6 RFC cases, 9 keyGen, 62 sigGen, 16 sigVer |
| 6 | Specification quirks recorded (`docs/DEVELOPMENT.md`) | done |
| 7 | Bridge theorems, or each executable function listed as tested only | LMS key generation, signing and verification encode VCVio's generalized XMSS (`publicKeyOf_eq`, `run_output_eq`, `verify_of_lmsVerify`); the tree equals its recursive specification (`tree_getElem`); the rest tested only (`docs/API_SURFACE.md`) |
| 8 | Correctness: honest signatures verify, for every parameter set | done (`OtsType.candidate_sign`, `LmsType.lmsVerify_sign`, `hssVerify_sign`) |
| 9 | Security: the scheme's notion as a bound on a named reduction under named assumptions | done: LMS (`byteScheme_strongUnforgeableAdvantage_le`), HSS (`hssScheme_strongUnforgeableAdvantage_le`) |
| 10 | The shared gates in CI (`assay-gates.yml`) | done |
| 11 | Differential tests against the reference (`Assay.Kat.Differential`, the `differential-command` of the gates) | done: seven HSS configurations of one to eight levels against cisco/hash-sigs under AddressSanitizer and UBSan (`scripts/Differential.lean`) |

## Milestones

One pull request per milestone, each with every test passing locally.

1. **L0, conformance.** The parameter tables, LM-OTS, LMS and HSS on byte arrays, the fetch
   and extraction scripts, every official vector, CI.
2. **L1, correctness** (done). For every parameter set, an honest LM-OTS, LMS and HSS signature
   verifies: chain composition (`chain_add`), the authentication path climbs to the root of
   the tree, and the byte encodings parse back.
3. **L2, security** (done). LMS first: LMS is an instance of VCVio's PRF-derived generalized
   XMSS (`HashSig.GXMSS`, ePrint 2025/055), the executable functions are proved to encode it,
   and VCVio's strong unforgeability bound carries over to them through
   `Assay.SyncEncoding`. Then HSS by composition: each level is the two-level scheme of
   `Assay.SyncHierarchy` (LMS certifying the next level's public key at each leaf), the
   levels nest, and the executable `hssSign` and `hssVerify` encode the nested scheme.
4. **L3, differential tests** (done) against a C reference (cisco/hash-sigs), through
   `Assay.Kat.Differential`.
