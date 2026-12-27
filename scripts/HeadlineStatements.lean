/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import LMS

/-!
# Headline statement freeze

Each `example` restates a headline theorem of `LMS` and proves it by the theorem itself.
If a pull request changes what a headline theorem claims, this file stops compiling, and the
edit to it is where reviewers see the change of claim. CI runs
`lake env lean scripts/HeadlineStatements.lean`. List each theorem of `docs/API_SURFACE.md`
here as it is proved.
-/

open LMS

example :
    otsTypes.map (fun t => (t.code, t.n, t.w, t.p, t.ls)) =
      [(1, 32, 1, 265, 7), (2, 32, 2, 133, 6), (3, 32, 4, 67, 4), (4, 32, 8, 34, 0),
       (5, 24, 1, 200, 8), (6, 24, 2, 101, 6), (7, 24, 4, 51, 4), (8, 24, 8, 26, 0),
       (9, 32, 1, 265, 7), (10, 32, 2, 133, 6), (11, 32, 4, 67, 4), (12, 32, 8, 34, 0),
       (13, 24, 1, 200, 8), (14, 24, 2, 101, 6), (15, 24, 4, 51, 4), (16, 24, 8, 26, 0)] :=
  OtsType.table

example :
    lmsTypes.map (fun t => (t.code, t.m, t.h)) =
      [(5, 32, 5), (6, 32, 10), (7, 32, 15), (8, 32, 20), (9, 32, 25),
       (10, 24, 5), (11, 24, 10), (12, 24, 15), (13, 24, 20), (14, 24, 25),
       (15, 32, 5), (16, 32, 10), (17, 32, 15), (18, 32, 20), (19, 32, 25),
       (20, 24, 5), (21, 24, 10), (22, 24, 15), (23, 24, 20), (24, 24, 25)] :=
  LmsType.table

example (t : OtsType) (hcode : t.code < 2 ^ 32) (ident : ByteArray) (q : Nat)
    (x : List ByteArray) (hx : x.length = t.p) (hxn : ∀ xi ∈ x, xi.size = t.n)
    (c : ByteArray) (hc : c.size = t.n) (message : ByteArray) :
    t.candidate ident q (t.sign ident q x c message) message = some (t.publicK ident q x) :=
  t.candidate_sign hcode ident q x hx hxn c hc message

example {t : LmsType} (ht : t ∈ lmsTypes) {ots : OtsType} (hots : ots ∈ otsTypes)
    (ident : ByteArray) (hident : ident.size = 16) (seed : ByteArray) (q : Nat)
    (hq : q < 2 ^ t.h) (c : ByteArray) (hc : c.size = ots.n) (message : ByteArray) :
    lmsVerify (t.publicKey ots ident (t.root (t.tree ots ident seed))) message
      (t.sign ots ident seed (t.tree ots ident seed) q c message) = true :=
  LmsType.lmsVerify_sign ht hots ident hident seed q hq c hc message

example (levels : List HssLevel) (hne : levels ≠ []) (hlen : levels.length ≤ 8)
    (hwf : ∀ lv ∈ levels, lv.lms ∈ lmsTypes ∧ lv.ots ∈ otsTypes ∧ lv.ident.size = 16 ∧
      lv.q < 2 ^ lv.lms.h)
    (message : ByteArray) :
    hssVerify (hssPublicKey levels) message (hssSign levels message) = true :=
  hssVerify_sign levels hne hlen hwf message

example (t : OtsType) (ht : t ∈ otsTypes) (s : ByteArray) (hs : s.size = t.n) :
    t.digits s = List.ofFn (n := t.u + IncomparableEncoding.Winternitz.checksumWidth t.u t.w)
      fun k => (IncomparableEncoding.Winternitz.word (t.payload s) (chainOrder _ _ k)).val :=
  OtsType.digits_eq_word ht s hs

example {lms : LmsType} {ots : OtsType} (hc : Gxmss.Compatible lms ots) (key : Gxmss.Key lms) :
    Gxmss.publicKeyOf lms ots key = Gxmss.encodePublicKey lms ots
      (GXMSS.PRFDerived.keys (Gxmss.hashInstance lms ots) (Gxmss.prfEval lms ots)
        (Gxmss.interpretation lms) key).1 :=
  Gxmss.publicKeyOf_eq hc key

example {lms : LmsType} {ots : OtsType} (hc : Gxmss.Compatible lms ots) (key : Gxmss.Key lms)
    (q : Fin (2 ^ lms.h)) (message : ByteArray) :
    Option.map (Gxmss.encodeSignature lms ots q) (GXMSS.PRFDerived.run (Gxmss.hashInstance lms ots)
      (Gxmss.encoding lms ots) (Gxmss.prfEval lms ots) (Gxmss.interpretation lms) 1 key q
        message).output = some (Gxmss.signatureOf lms ots key q message) :=
  Gxmss.run_output_eq hc key q message

example {lms : LmsType} {ots : OtsType} (hc : Gxmss.Compatible lms ots)
    (pk : GXMSS.PublicKey Gxmss.Ident (Gxmss.Hash lms)) (q : Fin (2 ^ lms.h))
    (message raw : ByteArray)
    (hv : lmsVerify (Gxmss.encodePublicKey lms ots pk) message raw = true)
    (hq : readU32 raw 0 = some q.val) :
    raw = Gxmss.encodeSignature lms ots q (Gxmss.readSignature lms ots raw) ∧
      GXMSS.verify (Gxmss.hashInstance lms ots) (Gxmss.encoding lms ots) pk q message
        (Gxmss.readSignature lms ots raw) = true :=
  Gxmss.verify_of_lmsVerify hc pk q message raw hv hq

example {lms : LmsType} {ots : OtsType} (hc : Gxmss.Compatible lms ots) (qs : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec ByteArray (Fin (2 ^ lms.h)) ByteArray
      ByteArray)
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv) :
    (Gxmss.byteScheme lms ots).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound (Gxmss.hashInstance lms ots)
        (Gxmss.encoding lms ots) (Gxmss.prf lms ots) (Gxmss.interpretation lms) 1 qs
        hc.width_pos hc.w_pos
        (Assay.SyncEncoding.reduce (Gxmss.encodePublicKey lms ots) (Gxmss.encodeSignature lms ots)
          (fun _ raw => Gxmss.readSignature lms ots raw) adv) :=
  Gxmss.byteScheme_strongUnforgeableAdvantage_le hc qs adv hqueries

example (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (hlevels : rest.length + 1 ≤ 8) (hc : Gxmss.AllCompatible top rest) (qs : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec ByteArray (Gxmss.Epoch top rest)
      ByteArray ByteArray)
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv) :
    (Gxmss.hssScheme top rest).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      Gxmss.hssBound qs top rest hc
        (Assay.SyncEncoding.reduce (fun pk => u32str (rest.length + 1) ++ pk)
          (fun _ body => u32str rest.length ++ body) (fun _ raw => raw.extract 4 raw.size)
          adv) :=
  Gxmss.hssScheme_strongUnforgeableAdvantage_le top rest hlevels hc qs adv hqueries

example (lms : LmsType) (ots : OtsType) (hc : Gxmss.Compatible lms ots) (key : Gxmss.Key lms)
    (q : Fin (2 ^ lms.h)) (message : ByteArray) :
    (Gxmss.byteScheme lms ots).verify (Gxmss.publicKeyOf lms ots key) q message
      (Gxmss.signatureOf lms ots key q message) = true :=
  Gxmss.byteScheme_verify_sign hc key q message

example (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (hlevels : rest.length + 1 ≤ 8) (hc : Gxmss.AllCompatible top rest)
    (seed : Gxmss.Seed top rest) (e : Gxmss.Epoch top rest) (message : ByteArray) :
    (Gxmss.hssScheme top rest).verify (u32str (rest.length + 1) ++ (Gxmss.bodyKey top rest seed).1)
      e message (hssSign (Gxmss.hssLevels top rest seed e) message) = true :=
  Gxmss.hssScheme_verify_sign top rest hlevels hc seed e message
