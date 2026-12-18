import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLift
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteRows

/-! # Direct logarithmic cost of a scalar lift

Normalize each raw rational before taking its finite part. The result
is exactly the multiplier that the one-dimensional lift would supply. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open RationalArithmetic (multiply)
open RationalFinitePart (family finiteRow entry finiteRow_read live subst_part)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (scalarFactors subst_under under_rounded)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)

theorem scalar_price {Γ : List (Fm PTm 1)} (M : PTm 2) (u m N D : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] scalarFactors (family (scalar M).factor)
      (finiteRow (multiply scalarOne M) u N D) m (pairT N u) D (var 0) := by
  unfold scalarFactors
  ipra_enter [_hi] with [hd] using [subst_pairT]
  rw [finiteRow_read]
  ipra_rw [entry,scalar_entry] using
    [subst_part,subst_under,subst_zabs,subst_numeratorOf,subst_denominatorOf]
  exact under_rounded _ (live _ _) (denominator_positive _) hd

#print axioms scalar_price

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
