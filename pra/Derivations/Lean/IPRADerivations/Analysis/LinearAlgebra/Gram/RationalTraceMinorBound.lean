import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceAmbientBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledIndex

/-! # Charge the change of constraint rows to the section pairing

Multiplying a block of constraint rows by a trace metric changes
the minor as well as the ambient determinant. Compare their product
with the square of the pairing before cancelling the lattice indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E I δ M P : PTm n}

/-- The tested minor need not be the minor used for the final bound. -/
theorem section_minor_bound (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] indexEquation J D E δ)
    (fac : Γ ⊢[PRAAx] I*P*denominatorOf J ≐ magnitude J)
    (cap : Γ ⊢[PRAAx] le (pw δ two * magnitude E) (pw M two * pw P two * denominatorOf E)) :
    Γ ⊢[PRAAx] le (pw I two * magnitude D) (pw M two * denominatorOf D) := by
  change Γ ⊢[PRAAx] le one (magnitude J) at nz
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le nz two) (denominator_positive E))
  have bound := mul_le_mul_left (pw I two) (mul_le_mul_right
    (pw (denominatorOf J) two * denominatorOf D) cap)
  unfold indexEquation at eq
  have scale := congrMul (.eqRefl (pw I two)) eq
  have sq : Γ ⊢[PRAAx] pw (magnitude J) two ≐ pw I two * pw P two * pw (denominatorOf J) two := by
    ipra_rw [← fac,pw_mul_bases (I*P) (denominatorOf J) two,pw_mul_bases I P two]
  refine le_congr (scale.eqSymm.eqTrans (by ipra_ring)) ?_ bound
  ipra_rw [sq]
  ipra_ring

variable {T G u b t h L m : PTm n}

/-- In b + 2t blocks, a unimodular underlying form permits a factor
Δ^t in the minor while keeping the projected scale L² = Δ^b. -/
theorem trace_minor_bound (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (dim : Γ ⊢[PRAAx] u ≐ b+(t+t))
    (small : Γ ⊢[PRAAx] le (magnitude (determinant G (u*h))) one) :
    let Δ := magnitude (determinant T h)
    let H := determinant (traceForm T G u h) (u*h)
    (Γ ⊢[PRAAx] pw L two ≐ pw Δ b) →
    (Γ ⊢[PRAAx] le (pw Δ (t+t)) P) →
    (Γ ⊢[PRAAx] le δ (m*pw Δ t)) →
    (Γ ⊢[PRAAx] le (pw δ two * magnitude H) (pw (m*L) two * pw P two * denominatorOf H)) := by
  intro Δ H scale gain minor
  have ambient : Γ ⊢[PRAAx] le (magnitude H) (pw L two * P) := by
    have cut := le_congr (trace_magnitude it ig).eqSymm (Common.mul_one_right _)
      (mul_le_mul_left (pw Δ u) small)
    refine le_trans cut (le_congr ?_ (.eqRefl _) (mul_le_mul_left (pw L two) gain))
    ipra_rw [scale,dim,pw_add Δ b (t+t)]
  have sq : Γ ⊢[PRAAx] le (pw δ two) (pw m two * P) := by
    refine le_trans (pw_le_pw two minor) (le_congr ?_ (.eqRefl _) (mul_le_mul_left (pw m two) gain))
    ipra_rw [pw_mul_bases m (pw Δ t) two,Common.pw_two (pw Δ t),pw_add Δ t t]
  have bound := Common.mul_le_mul (Common.mul_le_mul sq ambient) (denominator_positive H)
  refine le_congr (Common.mul_one_right _) (congrMul ?_ (.eqRefl _)) bound
  ipra_rw [pw_mul_bases m L two,Common.pw_two P]
  ipra_ring

#print axioms section_minor_bound
#print axioms trace_minor_bound

end LeanProofs.IPRA.Analysis.RationalMetricGraph
