/-
  LMS on Assay
  Copyright (c) 2026 swva-technologies. MIT License; see LICENSE.
-/

import Lake
open Lake DSL

package assayLms where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "36040eb35ddbda156396fb1e715198d217121208"

@[default_target]
lean_lib LMS where
  srcDir := "."
  globs := #[.andSubmodules `LMS]

-- The official test vectors (`lake exe vectors`), on Assay's ACVP runner.
lean_exe vectors where
  root := `Vectors
  srcDir := "scripts"

-- Differential tests against cisco/hash-sigs (`lake exe diff`), on Assay's differential runner;
-- `scripts/build_reference.sh` builds the C side first.
lean_exe diff where
  root := `Differential
  srcDir := "scripts"
