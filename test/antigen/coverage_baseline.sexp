; Antigen kernel-coverage floor — per-module covered/total from a PURE REPLAY of
; corpus.sexp + seeds.sexp + reach.sexp + coverage.sexp (no generation). A drop
; below any floor fails test/antigen/coverage_baseline_test.exs. Explicit updates:
;   mix antigen cover --record-new-coverage-baseline
;   mix antigen cover --refresh-existing-coverage-baseline (no record changes or floor reductions)
(cover-floor Cure.Core.Certificate 188 210)
(cover-floor Cure.Core.Conv 85 93)
(cover-floor Cure.Core.Eval 108 118)
(cover-floor Cure.Core.Inductive 112 152)
(cover-floor Cure.Core.Kernel 552 677)
(cover-floor Cure.Core.Normalise 118 124)
(cover-floor Cure.Core.Quote 40 41)
(cover-floor Cure.Core.Serialize 151 192)
(cover-total 1354 1607)
