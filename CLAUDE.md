# CLAUDE.md — assay-lms project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

assay-lms is a Lean 4 model of the stateful hash-based signatures LMS and HSS (RFC 8554;
RFC 9858 and NIST SP 800-208 for the SHA-256/192 and SHAKE256 parameter sets) on the Assay
framework (github.com/swva-technologies/assay) and VCVio: an executable model that
reproduces every official test vector (the RFCs' test cases and the NIST ACVP LMS vector sets)
byte for byte, and proofs about the construction. The target (specifications, ACVP-Server
commit) is in `docs/PLAN.md`.

The Lean library and namespace are `LMS`. Never declare anything in a top-level
`Torsor` namespace (Mathlib has `class Torsor`); Assay's namespace is `Assay`.

For state, see `docs/PLAN.md` (milestones and the scheme contract), `docs/API_SURFACE.md`
(headline declarations and status) and `docs/DEVELOPMENT.md` (design and specification
quirks).

## Build and run

```bash
./scripts/setup_lean_env.sh
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build
lake build LMS.Parameters   # one module
.lake/packages/assay/gates/axiom_audit.sh LMS
lake env lean scripts/HeadlineStatements.lean
./scripts/fetch_vectors.sh       # ACVP vector sets and RFC test cases into kat/, SHA-256 checked
lake exe vectors                 # ACVP_TESTS, ACVP_FIRST, ACVP_SETS bound the run
./scripts/build_reference.sh     # cisco/hash-sigs, sanitized, behind the NIST API (needs libcrypto)
lake exe diff                    # differential tests; DIFF_CASES, DIFF_SEED, DIFF_FILES bound the run
```

## Source layout

```
LMS.lean                 Root import file
LMS/
  Parameters.lean        Hash functions, the 16 LM-OTS and 20 LMS types; sizes proved equal to the tables
  Hash.lean              The hash of each type on byte arrays; u32str, u16str, u8str
  Ots.lean               LM-OTS: digits, checksum, chains, private key, signing, candidate public key
  Tree.lean              LMS: the Merkle tree, signing with the authentication path, verification
  Hss.lean               HSS: signature parsing, verification, signing from each level's seed
  Bytes.lean             Sizes of the encodings, reading u32str back, slicing concatenations
  TreeSpec.lean          The tree as a recursive specification; the executable tree holds its nodes
  Correctness.lean       Honest LM-OTS, LMS and HSS signatures verify
  Checksum.lean          LM-OTS digits as VCVio's Winternitz word, through the checksum-reversing chainOrder
  Gxmss.lean             LMS as VCVio's PRF-derived generalized XMSS
  GxmssBytes.lean        The executable key generation, signing and verification encode it
  Security.lean          Strong unforgeability of the executable LMS functions (VCVio's bound)
  HssSecurity.lean       HSS as nested two-level schemes (Assay.SyncHierarchy); its bound, every level
scripts/
  setup_lean_env.sh      Lean environment setup
  HeadlineStatements.lean Headline statement freeze
  Vectors.lean           The official vectors (`lake exe vectors`) on Assay's ACVP runner
  fetch_vectors.sh       Fetches the ACVP vector sets and the RFC texts, checked by SHA-256
  extract_rfc_vectors.py Turns the RFC test cases into vector sets in ACVP's JSON layout
  Differential.lean      Differential tests (`lake exe diff`) against cisco/hash-sigs
  build_reference.sh     Fetches cisco/hash-sigs at a pinned commit and builds the drivers
differential/
  api.h, lms_nist_api.c  cisco/hash-sigs behind the NIST signature API, for Assay's driver
docs/
  PLAN.md                Target, reuse and milestones
  API_SURFACE.md         Headline declarations and status
  DEVELOPMENT.md         Design and specification quirks
```

**Dependencies.** `lakefile.lean` requires Assay at a pinned commit; Mathlib and VCVio come
through it. To move them, bump Assay first, then this pin, keep `lean-toolchain` equal to
Assay's, and pin the workflow in `.github/workflows/lean4-build.yml` to the same commit.

Before committing any `.lean` file, build that module with `lake build <Module.Path>`.

## Conventions

- `autoImplicit := false`; import only the Mathlib modules needed, never `import Mathlib`.
- Every file under `LMS/` starts with `module`, imports its API with `public import`,
  and opens `@[expose] public section`. `scripts/*.lean` are not modules.
- One commit per completed work unit; every commit builds.
- No `axiom`, no `sorry`. Cryptographic assumptions are `Prop`-valued hypotheses.
- Generic results go upstream: a lemma that does not mention LMS belongs in Assay, a
  generic primitive (a block cipher, a hash, a generator) in VCVio's `VCVio/Algorithms/`.
- Names describe content, never provenance: no workstream, phase, audit, step, session or
  temporary markers in identifiers (Assay's `gates/check_naming.sh` in CI).
- Executable code on byte arrays; each executable function is proved equal to a
  mathematical specification or listed as tested only in `docs/API_SURFACE.md`.

## Absolute policies

- **Security-by-docstring prohibition.** An identifier named after a security property must
  prove it or carry it as an explicit hypothesis.
- **Release messaging.** Every external claim states the result's status from
  `docs/API_SURFACE.md`: Proved, Proved under assumption (name the assumption), Statement
  only (never cited), Tested.
- **Pull requests.** No agent-session URLs in PR bodies or review comments.
- **Findings about the reference.** A crash, an out-of-bounds access or a divergence from the
  specification is reported to the maintainer before anything else, and stays out of public
  repositories until its disclosure.

## Pre-merge checks

CI calls Assay's reusable workflow `assay-gates.yml` with roots `LMS`: the build
without warnings, no `sorry`, no `axiom` declarations, manifest drift, hypothesis
consumption, the axiom audit, the headline statement freeze, the naming rule on new
declarations, every test vector (`lake exe vectors`), and the differential tests against
cisco/hash-sigs (`lake exe diff`, two cases of three configurations).
