import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIndexFactor

/-! # Cancellation of discriminant powers in the bordered determinant identity

The retained columns account for p rational dimensions. They enter
the section twice but the ambient space once. The difference supplies
the exponent in the original bordered determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h u l k p r j w Δ M f i I z D : PTm n}

theorem jacobi_exponents (hh : Γ ⊢[PRAAx] le one h)
    (size : Γ ⊢[PRAAx] k+k+p+l*h ≐ u*h) (cols : Γ ⊢[PRAAx] p ≐ j*h)
    (dim : Γ ⊢[PRAAx] k+p ≐ h*r) :
    Γ ⊢[PRAAx] u+j ≐ l+(r+r) := by
  apply Common.mul_cancel_eq (Common.pos_of_one_le hh)
  have left : Γ ⊢[PRAAx] h*(u+j) ≐ u*h+j*h := by ipra_ring
  have right : Γ ⊢[PRAAx] h*(l+(r+r)) ≐ l*h+(h*r+h*r) := by ipra_ring
  refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
  ipra_rw [← size,← cols,← dim]
  ipra_ring

theorem jacobi_scale (hw : Γ ⊢[PRAAx] le one w)
    (hi : Γ ⊢[PRAAx] le one i)
    (dim : Γ ⊢[PRAAx] u+j ≐ l+(r+r))
    (idx : Γ ⊢[PRAAx] I*(z*pw Δ r) ≐ i)
    (gram : Γ ⊢[PRAAx] f ≐ w*pw M two*pw Δ j)
    (eq : Γ ⊢[PRAAx] pw i two*w*magnitude D ≐ f*pw Δ u*denominatorOf D) :
    Γ ⊢[PRAAx] pw (I*z) two*magnitude D ≐ pw M two*pw Δ l*denominatorOf D := by
  have pos := OrderTactics.one_le_of_mul_right
    (OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) idx.eqSymm hi))
  have powers : Γ ⊢[PRAAx] pw Δ u*pw Δ j ≐ pw Δ l*pw (pw Δ r) two := by
    ipra_rw [← pw_add Δ u j,dim,pw_add Δ l (r+r),pw_add Δ r r,Common.pw_two (pw Δ r)]
  apply Common.mul_cancel_eq (Common.pos_of_one_le
    (Common.one_le_mul _ _ hw (pw_one_le pos two)))
  have sq := pw_mul_bases (Γ := Γ) (I*z) (pw Δ r) two
  have prod := (mul_assoc I z (pw Δ r)).eqTrans idx
  ipra_rw [prod] at sq
  ipra_rw [sq,gram] at eq
  have out : Γ ⊢[PRAAx] w*pw M two*pw Δ j*pw Δ u*denominatorOf D ≐
      w*pw M two*(pw Δ u*pw Δ j)*denominatorOf D := by ipra_ring
  have rhs := eq.eqTrans out
  ipra_rw [powers] at rhs
  exact (Prf.eqTrans (by ipra_ring) (rhs.eqTrans (by ipra_ring)))

#print axioms jacobi_exponents
#print axioms jacobi_scale

end LeanProofs.IPRA.Analysis.RationalMetricGraph
