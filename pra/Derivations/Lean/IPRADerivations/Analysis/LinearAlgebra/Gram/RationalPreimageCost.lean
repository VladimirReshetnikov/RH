import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex

/-! # Pulling a discriminant lower bound back through an integral column change

A determinant cap I costs at most I². Only a positive denominator
is cancelled, so the argument also covers singular changes of columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalMatrixAlgebra (matMul matEq_refl)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pullback {x y u v j I D : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (eq : Γ ⊢[PRAAx] x*v ≐ j*j*y*u)
    (cap : Γ ⊢[PRAAx] le j I) (low : Γ ⊢[PRAAx] le (D*u) x) :
    Γ ⊢[PRAAx] le (D*v) (pw I two*y) := by
  refine le_trans (b := j*j*y) ?_ ?_
  · apply Common.mul_cancel_le hu
    exact le_congr (by ipra_ring) (eq.eqTrans (by ipra_ring)) (mul_le_mul_right v low)
  ipra_rw [Common.pw_two I]
  exact mul_le_mul_right y (Common.mul_le_mul cap cap)

theorem preimage_cost {S J B a p I D : PTm n}
    (ia : Γ ⊢[PRAAx] integerMatrix S p)
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant S p)) I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc J (matMul B S a p p) a p))
      (magnitude (disc J (matMul B S a p p) a p))) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc J B a p)) (pw I two*magnitude (disc J B a p)) :=
  pullback (denominator_positive _) (change J B _ S a p (matEq_refl _ a p) ia) cap low

#print axioms preimage_cost

end LeanProofs.IPRA.Analysis.RationalCommonIndex
