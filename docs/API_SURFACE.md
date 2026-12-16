# API surface

Headline declarations of `LMS` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the test vectors, not a
theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `LMS.HashFn`, `LMS.OtsType`, `LMS.LmsType`, `LMS.otsTypes`, `LMS.lmsTypes` | `LMS/Parameters.lean` | Data |
| `LMS.OtsType.table`: the derived `p` and `ls` of the 16 LM-OTS types are RFC 8554 Table 1 and RFC 9858 Table 1's | `LMS/Parameters.lean` | Proved |
| `LMS.LmsType.table`: the 20 LMS types' codes, `m` and `h` are RFC 8554 Table 2 and RFC 9858 Table 2's | `LMS/Parameters.lean` | Proved |
| `LMS.LmsType.node`: the tree as a recursive specification (RFC 8554 Algorithm 5) | `LMS/TreeSpec.lean` | Definition |
| `LMS.LmsType.tree_getElem`: node `j` of level `lv` of the executable tree is `node lv j` | `LMS/TreeSpec.lean` | Proved |
| `LMS.LmsType.climb_node`: climbing from a node along its siblings reaches the root | `LMS/TreeSpec.lean` | Proved |
| `LMS.OtsType.candidate_sign`: the candidate public key of an LM-OTS signature is the signer's public key hash, for `p` private elements of `n` bytes and an `n`-byte randomizer | `LMS/Correctness.lean` | Proved |
| `LMS.LmsType.lmsVerify_sign`: an LMS signature at a leaf `q < 2^h` verifies under the tree's public key, for known types, a 16-byte identifier and an `n`-byte randomizer | `LMS/Correctness.lean` | Proved |
| `LMS.hssVerify_sign`: an HSS signature over one to eight well-formed levels (`HssLevel.WellFormed`) verifies under the HSS public key | `LMS/Correctness.lean` | Proved |
| `LMS.OtsType.ofCode?`, `ofName?`, `LMS.LmsType.ofCode?`, `ofName?` | `LMS/Parameters.lean` | Tested (all vectors) |
| `LMS.HashFn.digest`, `LMS.u32str`, `u16str`, `u8str`, `readU32`, `concatBytes` | `LMS/Hash.lean` | Tested (all vectors) |
| `LMS.OtsType.coef`, `cksm`, `digits`, `chainStep`, `privateElement`, `privateKey`, `randomizer`, `publicK`, `messageHash`, `sign`, `candidate` | `LMS/Ots.lean` | Tested: RFC key generation and signing, every verification |
| `LMS.LmsType.leafHash`, `interiorHash`, `tree`, `publicKey`, `path`, `sign`, `climb`; `LMS.LmsPublicKey.parse?`, `candidate`; `LMS.lmsVerify` | `LMS/Tree.lean` | Tested: ACVP keyGen, sigGen and sigVer; the RFC cases |
| `LMS.lmsSignatureLength?`, `lmsPublicKeyLength?`, `splitHss`, `hssStep`, `HssLevel.publicKey`, `HssLevel.signLeaf`, `hssBody`, `hssPublicKey`, `hssSign`, `hssVerify` | `LMS/Hss.lean` | Tested: the RFC cases; 1, 8 and 9 levels (`levelBound`, more than 8 rejected) |

Every executable function above is tested only: no function is proved equal to a separate
specification, except the tree (`tree_getElem`). The correctness theorems are about these
executable functions themselves.
