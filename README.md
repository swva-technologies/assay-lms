# assay-lms

LMS and HSS (RFC 8554; the SHA-256/192 and SHAKE256 parameter sets of RFC 9858 and NIST
SP 800-208) on [Assay](https://github.com/swva-technologies/assay): the stateful hash-based
signatures as executable Lean on byte arrays, checked byte for byte against every official
test vector, with theorems on the same definitions.

**Target.** RFC 8554, RFC 9858 and NIST SP 800-208, with the NIST ACVP-Server vector sets at
a pinned commit: recorded in [`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets: 16 LM-OTS and 20 LMS types | data; `p`, `ls` and sizes proved equal to the RFC tables |
| LM-OTS, LMS and HSS key generation, signing, verification | executable, on byte arrays |
| RFC 8554 Appendix F (2 HSS cases), RFC 9858 Appendix A (4 cases) | all match: verification, and key generation and signing from the RFCs' seeds |
| ACVP LMS keyGen (9), sigGen (62), sigVer (16), revisions 1.0 and SP800-208 | all match |
| Differential tests against cisco/hash-sigs (sanitized), 7 HSS configurations of 1 to 8 levels | keys, signatures and verdicts agree on fresh random inputs and modified ones |
| Correctness (honest signatures verify) | proved for LM-OTS, LMS and HSS (one to eight levels), every parameter set |
| Security | LMS: strong unforgeability of the executable functions bounded by VCVio's bound for PRF-derived generalized XMSS, which is a sum of named reductions' advantages; HSS (one to eight levels): the same, summed over every level of every certified chain (Proved). The verifier in these bounds also checks that the signature's leaf indices are the forgery's epoch; that honest signatures pass this check is not yet proved |

Each theorem's status (Proved, Proved under assumption, Statement only, Tested) is in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); cite results only with it.

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the LMS library
./scripts/fetch_vectors.sh      # the ACVP vector sets and the RFC test cases into kat/
lake exe vectors                # every vector; ACVP_TESTS=<n> (per group), ACVP_FIRST=<i>,
                                #   ACVP_SETS=<LMS type>/<LM-OTS type>,... bound the run
./scripts/build_reference.sh    # cisco/hash-sigs under ASan and UBSan (needs libcrypto)
lake exe diff                   # differential tests against it; DIFF_CASES, DIFF_SEED,
                                #   DIFF_FILES=<configuration>,... bound the run
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule, every test vector, and two differential cases of three HSS configurations.
