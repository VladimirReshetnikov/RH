import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnGauge

/-! # Transport a gauge along an integral linear map

An integral r by d matrix gives a gauge on columns of length d from
one on columns of length r. No rank assumption is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_neg)
open RationalLocalInversion (scaleMat_mul_left)
open RationalMatrixAlgebra (matMul matMul_congr_right)
open RationalMatrixTraceAndProjectors (matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r d G : PTm n} {s : PTm n → PTm n}

theorem Gauge.pullback (hs : Gauge Γ r s) (ig : Γ ⊢[PRAAx] integerRect G r d) :
    Gauge Γ d (fun X => s (matMul G X r d one)) where
  congr ix iy h := hs.congr (integer_mul ig ix) (integer_mul ig iy)
    (matMul_congr_right G r d one h)
  scale q {_} ix := (hs.congr (integer_mul ig (integer_scale q ix))
    (integer_scale q (integer_mul ig ix)) (scaleMat_mul_left _ G _ r d one)).eqTrans
      (hs.scale q (integer_mul ig ix))
  sub ix iy := by
    have u := integer_mul ig ix
    have v := integer_mul ig iy
    have h := hs.congr (integer_mul ig (integer_add ix (integer_neg iy)))
      (integer_add u (integer_neg v)) (matMul_sub_right G _ _ r d one)
    exact le_congr h.eqSymm (.eqRefl _) (hs.sub u v)

#print axioms Gauge.pullback

end LeanProofs.IPRA.Analysis.RationalColumnHeight
