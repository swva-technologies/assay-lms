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
| `LMS.OtsType.ofCode?`, `ofName?`, `LMS.LmsType.ofCode?`, `ofName?` | `LMS/Parameters.lean` | Tested (all vectors) |
| `LMS.HashFn.digest`, `LMS.u32str`, `u16str`, `u8str`, `readU32`, `concatBytes` | `LMS/Hash.lean` | Tested (all vectors) |
| `LMS.OtsType.coef`, `cksm`, `digits`, `chainStep`, `privateElement`, `privateKey`, `randomizer`, `publicK`, `messageHash`, `sign`, `candidate` | `LMS/Ots.lean` | Tested: RFC key generation and signing, every verification |
| `LMS.LmsType.leafHash`, `interiorHash`, `tree`, `publicKey`, `path`, `sign`, `climb`; `LMS.LmsPublicKey.parse?`, `candidate`; `LMS.lmsVerify` | `LMS/Tree.lean` | Tested: ACVP keyGen, sigGen and sigVer; the RFC cases |
| `LMS.lmsSignatureLength?`, `lmsPublicKeyLength?`, `splitHss`, `HssLevel.publicKey`, `hssPublicKey`, `hssSign`, `hssVerify` | `LMS/Hss.lean` | Tested: the RFC cases; 1, 8 and 9 levels (`levelBound`, more than 8 rejected) |

Every executable function above is tested only; milestone L1 (`docs/PLAN.md`) is to prove that
honest signatures verify.
