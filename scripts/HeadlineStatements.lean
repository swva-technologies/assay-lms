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
