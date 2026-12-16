# Design

How the model is organised, which parts are executable and which are specifications, and
each place where the specification documents, the vectors and the model disagree.

## Layers

* **`LMS/Parameters.lean`**: the four hash functions and the LM-OTS and LMS types as data, with
  `u`, `v`, `ls`, `p` computed by RFC 8554 Appendix B and proved equal to the tables.
* **`LMS/Hash.lean`**: the hash of each type on byte arrays (VCVio's SHA-256 and SHAKE256,
  truncated) and the integer encodings.
* **`LMS/Ots.lean`**: LM-OTS (RFC 8554 § 4). The chain is VCVio's `IndexedChain.chain`, with
  position `j` the chain's iteration index, so signing runs positions `0 .. a - 1` and
  verification `a .. 2^w - 2`.
* **`LMS/Tree.lean`**: LMS (§ 5): the tree as a list of levels from the leaves up, signing with the
  authentication path, verification by climbing from the leaf.
* **`LMS/Hss.lean`**: HSS (§ 6): parsing a signature into its levels by their type codes,
  verification (one to eight levels, § 6), and signing from each level's seed and leaf.
* **`LMS/Bytes.lean`**: sizes of the encodings and hashes; reading `u32str` back; slicing a
  concatenation of equal-length arrays into its parts.
* **`LMS/TreeSpec.lean`**: the tree as a recursive specification, `LmsType.node`. The
  executable tree is built level by level (`levelsFrom`, `levelUp`) so that level `lv` is
  `levelUp` applied `lv` times to the leaves, which makes its nodes `node lv j` by induction
  (`tree_getElem`). Climbing from node `j` of level `lv` along its siblings reaches the root
  (`climb_node`).
* **`LMS/Correctness.lean`**: honest signatures verify. LM-OTS composes the signer's and the
  verifier's chain runs with VCVio's `chain_add`. LMS reads the signature back field by field
  (type codes, sizes, the LM-OTS signature, each path node) and climbs to the root. HSS
  inducts over the levels (`splitHss_hssBody`): with the signature, public key and remainder
  generalized to opaque byte strings, the proof never unfolds a tree.
* **`scripts/Vectors.lean`** (`lake exe vectors`): the vectors on `Assay.Kat.Acvp`.

Every function is executable and tested by the vectors; the correctness theorems are about
these same functions.

## The vectors

| Vector set | Records | Checks |
|------------|---------|--------|
| RFC 8554 Appendix F | 2 (HSS, `L = 2`: H5/W8 over H5/W8; H10/W4 over H5/W8) | verification; case 2 also key generation and signing from its two seeds |
| RFC 9858 Appendix A | 4 (SHA-256/192 H5/W8, SHAKE256/192 H5/W8, SHAKE256/256 H5/W8, SHA-256/192 H20/W4) | verification, key generation and signing from the seed; for H20 only the LM-OTS part (see below) |
| ACVP `LMS-keyGen-1.0` | 9 (SHA-256/192, H5/W2 and H10/W1) | the public key from `SEED` and `I` |
| ACVP `LMS-sigGen-1.0`, `-SP800-208` | 20, 42 | the signature verifies (the records carry no private key) |
| ACVP `LMS-sigVer-1.0`, `-SP800-208` | 8, 8 | the verdict, including modified signatures, headers and messages |

The whole run takes about 15 s. A tree of height above `LMS_FULL_TREE_MAX_HEIGHT` (default
15) is not built: RFC 9858's H20 case would need `2^20` leaves of 51 chains each; its
LM-OTS signature is checked from the seed, and the whole signature by verification.

## Specification quirks

| Where | Document says | Vectors do | The model follows |
|-------|---------------|------------|-------------------|
| The randomizer `C` (RFC 8554 Algorithm 3) | chosen by the signer, `n` bytes | every RFC 8554 and RFC 9858 vector with a private key uses `C = H(I || u32str(q) || u16str(0xfffd) || u8str(0xff) || SEED)` (the cisco/hash-sigs convention) | that derivation, `OtsType.randomizer`; verification does not depend on it |
| Private key elements (Appendix A) | a `MAY`: any secure generation is allowed | Appendix A's derivation | Appendix A (`OtsType.privateElement`) |
| ACVP sigGen | a signature-generation test | the records give no private key | sigGen records are checked by verification |
| RFC 9858 test case 3 | headed "SHA-256/256" | the types are SHAKE256/256 (`0x0f`, `0x0c`), as the figure captions say | the type codes |
