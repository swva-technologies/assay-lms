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
| `LMS.OtsType.digits_eq_word`: the LMS digits of `Q \|\| Cksm(Q)` are VCVio's Winternitz word of `Q`'s digits (low-first checksum), read through the involution `chainOrder` | `LMS/Checksum.lean` | Proved |
| `LMS.Gxmss.scheme`: LMS as VCVio's PRF-derived generalized XMSS (`hashInstance`, `encoding`, `prf`, `interpretation`; one signing attempt) | `LMS/Gxmss.lean` | Definition |
| `LMS.Gxmss.publicKeyOf_eq`, `run_output_eq`, `verify_of_lmsVerify`: the executable LMS public key and signature encode the generalized scheme's, and a signature that `lmsVerify` accepts at its leaf encodes one the generalized scheme accepts (`encodeSignature_readSignature`, `toBytes_merkleRoot`, `toBytes_climb`), for an LMS and an LM-OTS type of the tables with the same hash (`Compatible`) | `LMS/GxmssBytes.lean` | Proved |
| `LMS.Gxmss.byteScheme_strongUnforgeableAdvantage_le`: the executable LMS functions, one epoch per leaf (`byteScheme`): an adversary with at most `qs` signing queries has strong unforgeability advantage at most VCVio's `GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound` for the named adversary `Assay.SyncEncoding.reduce …`: the PRF advantage of VCVio's named reduction against `(I, SEED)` plus the generalized scheme's tweakable-hash and encoding terms | `LMS/Security.lean` | Proved (a bound by the advantages of named reductions; no assumption is made that they are small) |
| `LMS.Gxmss.levelScheme_strongUnforgeableAdvantage_le`: one HSS level, LMS over a byte scheme with seed-derived keys (`Assay.SyncHierarchy.scheme` with the signature `sig \|\| pub \|\| rest`): at most the LMS bound for the outer reduction, which signs each leaf once, plus the inner scheme's advantage against the inner reduction at each leaf | `LMS/HssSecurity.lean` | Proved (a bound by the advantages of named reductions) |
| `LMS.Gxmss.bodyScheme_strongUnforgeableAdvantage_le`: the nested levels for a list of types, against an adversary with at most `qs` signing queries: at most `hssBound` | `LMS/HssSecurity.lean` | Proved (a bound by the advantages of named reductions) |
| `LMS.Gxmss.hssScheme_strongUnforgeableAdvantage_le`: the executable HSS functions (`hssScheme`: `hssPublicKey`, `hssSign`, `hssVerify`), one to eight levels of compatible types (`AllCompatible`), an adversary with at most `qs` signing queries: strong unforgeability advantage at most `hssBound` for the named adversary `Assay.SyncEncoding.reduce …`, the LMS bound of every level of every certified chain | `LMS/HssSecurity.lean` | Proved (a bound by the advantages of named reductions; no assumption is made that they are small) |
| `LMS.Gxmss.byteScheme_verify_sign`, `LMS.Gxmss.hssScheme_verify_sign`: honest signatures pass the security schemes' verifiers, leaf check included: an LMS signature at leaf `q` verifies at epoch `q`, and an HSS signature (one to eight levels of compatible types) at an epoch verifies at that epoch (`epochsMatch_of_leaves`, `splitHss_hssBody`) | `LMS/HssSecurity.lean` | Proved |
| `LMS.Gxmss.hssScheme_sign`, `hssScheme_verify`, `concatBytes_hssBody`, `bodyScheme_verify_of_splitHss`: `hssSign` is `u32str(L - 1)` followed by the nested scheme's signature, and a signature that `hssVerify` accepts at its leaves is one that the nested scheme accepts | `LMS/HssSecurity.lean` | Proved |
| `LMS.OtsType.ofCode?`, `ofName?`, `LMS.LmsType.ofCode?`, `ofName?` | `LMS/Parameters.lean` | Tested (all vectors) |
| `LMS.HashFn.digest`, `LMS.u32str`, `u16str`, `u8str`, `readU32`, `concatBytes` | `LMS/Hash.lean` | Tested (all vectors) |
| `LMS.OtsType.coef`, `cksm`, `digits`, `chainStep`, `privateElement`, `privateKey`, `randomizer`, `publicK`, `messageHash`, `sign`, `candidate` | `LMS/Ots.lean` | Tested: RFC key generation and signing, every verification |
| `LMS.LmsType.leafHash`, `interiorHash`, `tree`, `publicKey`, `path`, `sign`, `climb`; `LMS.LmsPublicKey.parse?`, `candidate`; `LMS.lmsVerify` | `LMS/Tree.lean` | Tested: ACVP keyGen, sigGen and sigVer; the RFC cases |
| `LMS.lmsSignatureLength?`, `lmsPublicKeyLength?`, `splitHss`, `hssStep`, `HssLevel.publicKey`, `HssLevel.signLeaf`, `hssBody`, `hssPublicKey`, `hssSign`, `hssVerify` | `LMS/Hss.lean` | Tested: the RFC cases; 1, 8 and 9 levels (`levelBound`, more than 8 rejected) |

The tree is proved equal to its recursive specification (`tree_getElem`), and LMS key
generation, signing and verification are proved to encode VCVio's generalized XMSS
(`publicKeyOf_eq`, `run_output_eq`, `verify_of_lmsVerify`), and HSS signing and
verification to encode the nested two-level schemes (`hssScheme_sign`, `hssScheme_verify`); the
byte helpers of that bridge
(`toBytes`, `ofBytes`, `encodeSignature`, `readSignature`) are proved to invert each other where
it is used. Every other executable function above is tested only. The correctness theorems are
about these executable functions themselves.

The security theorems are about `byteScheme` and `hssScheme`, whose verifiers are `lmsVerify` and
`hssVerify` with one more check: that the signature's leaf indices are the forgery's epoch. Honest signatures pass it
(`byteScheme_verify_sign`, `hssScheme_verify_sign`). That a signature `lmsVerify` or `hssVerify`
accepts passes it at the leaves it names is argued in `docs/DEVELOPMENT.md`, not proved.
