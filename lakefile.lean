/-
  LMS on Assay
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
require assay from git "https://github.com/swva-technologies/assay" @ "e46489c0a0e3e934c7acaf0097a5968a1e3957fc"

@[default_target]
lean_lib LMS where
  srcDir := "."
  globs := #[.andSubmodules `LMS]

-- The official test vectors (`lake exe vectors`), on Assay's ACVP runner.
lean_exe vectors where
  root := `Vectors
  srcDir := "scripts"
