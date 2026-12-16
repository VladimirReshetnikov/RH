import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullTestBound
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeTraceFactors


/-! # Trace normalization in the three determinants of a lattice basis

The full determinant may include the trace factor in every field
dimension. The common and exceptional bounds pay for their own
dimensions, leaving just the power for the complementary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_split le_abs)
open RationalArgmin (rationalLE denominator_positive eq_le)
open RationalBlockLeftInverse (two_prefixes)
open RationalDivision (rationalEq_refl)
open RationalGramFactors (disc three_blocks)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ T M N f z Δ p q i k c d : PTm n}

def traceGauge (x : Cut n) (M N f c d : PTm n) :=
  squared M x.rank f (peak N f c d) x.weight

theorem trace_bounds (x : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le one x.index)
    (scale : Γ ⊢[PRAAx] T ≐ x.index*x.weight)
    (hΔ : Γ ⊢[PRAAx] le one Δ) (dim : Γ ⊢[PRAAx] k ≐ p+q+i)
    (inv : Γ ⊢[PRAAx] matEq (matMul x.inverse (x.basis b m) (x.width+m) b (x.width+m))
      (identityMat (x.width+m)) (x.width+m) (x.width+m))
    (hc : Γ ⊢[PRAAx] le (D*pw Δ p*denominatorOf (disc H x.common b x.p))
      (pw I two*magnitude (disc H x.common b x.p)))
    (hu : Γ ⊢[PRAAx] x.middleBound H b N f c d z Δ q)
    (hz : Γ ⊢[PRAAx] x.full H b m τ M f)
    (cap : Γ ⊢[PRAAx] le (pw x.minor two) (pw Δ k*pw d two)) :
    let A := x.value H b m
    Γ ⊢[PRAAx] splitBound D (pw Δ i*x.traceGauge M N f c d) T z I τ (magnitude A) (denominatorOf A) ⋏
      rationalLE A (scalarAbs A) := by
  intro A
  let C := disc H x.common b x.p
  let U := disc H (x.middle H b) b x.q
  let Z := disc H (x.basis b m) b (x.width+m)
  have piv := two_prefixes H x.common x.extra x.last x.inverse b x.p x.q m sh ph inv
  have product := three_blocks H x.common x.extra x.last b x.p x.q m sh piv.andE₁ piv.andE₂
  have prod := RationalSplitFractions.split_le (denominator_positive C)
    (denominator_positive U) (denominator_positive A) (denominator_positive Z)
    (abs_split product) (rationalEq_refl (scalarAbs C))
    (rationalEq_refl (scalarAbs U)) (rationalEq_refl (scalarAbs A))
    (eq_le (rationalEq_refl (scalarAbs Z)))
  refine .andI (trace_factors (denominator_positive C) (denominator_positive U)
    hd hi (denominator_positive Z) (denominator_positive A) hΔ dim hc hu prod ?_
    (squared_scale M x.rank f (peak N f c d) scale)) (le_abs A)
  exact le_trans hz (le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (pw M (two*x.rank*f)) two*denominatorOf Z) cap))

#print axioms trace_bounds

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
