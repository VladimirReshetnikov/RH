import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex

/-! # Full discriminant bound under a level restriction

A basis at the level is obtained by an integral change of columns.
The absolute determinant of the change bounds the cost before squaring.
The torsion and row index stay on the left throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalMatrixAlgebra (matEq matMul)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale {u v i a c t d g : PTm n}
    (hv : Γ ⊢[PRAAx] le one v)
    (mul : Γ ⊢[PRAAx] a*v ≐ i*i*c*u)
    (cap : Γ ⊢[PRAAx] le i g) (base : Γ ⊢[PRAAx] le (pw t two*c) (pw d two*v)) :
    Γ ⊢[PRAAx] le (pw t two*a) (pw (g*d) two*u) := by
  have both := Common.mul_le_mul (Common.mul_le_mul cap cap) base
  apply Common.mul_cancel_le hv
  have rearrange : Γ ⊢[PRAAx] v*(pw t two*a) ≐ pw t two*(a*v) := by ipra_ring
  ipra_rw [rearrange,mul]
  exact le_congr (by ipra_ring) (by ipra_pow_eq) (mul_le_mul_right u both)

theorem level_index (H F W B b p t d g : PTm n)
    (eq : Γ ⊢[PRAAx] matEq W (matMul F B b p p) b p)
    (int : Γ ⊢[PRAAx] integerMatrix B p)
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant B p)) g)
    (base : Γ ⊢[PRAAx] le (pw t two*magnitude (disc H F b p))
      (pw d two*denominatorOf (disc H F b p))) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (disc H W b p))
      (pw (g*d) two*denominatorOf (disc H W b p)) :=
  scale (denominator_positive (disc H F b p)) (change H F W B b p eq int) cap base

#print axioms level_index

end LeanProofs.IPRA.Analysis.RationalCommonIndex
