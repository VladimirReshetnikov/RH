import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTranslateLive
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalMembership

/-! # Divisibility in a translated box

Write T and S for the translates of X and Y. From TV = S we
get T(V − e) = Y − X. The right side has height at most twice
the box radius, so V is the unit and X = Y. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_congr height_sub)
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub matEq_of_matSub_zero matAdd_cancel_right)
open RationalOrthogonalBasis (vecZero_matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y U : PTm n}

theorem translate_rigid (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hx : Γ ⊢[PRAAx] le (height X d) m)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hy : Γ ⊢[PRAAx] le (height Y d) m)
    (mem : Γ ⊢[PRAAx] principalMem E d (unitTranslate e d D m X) (unitTranslate e d D m Y)) :
    Γ ⊢[PRAAx] matEq X Y d one := by
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have it := translate_integer D m ie ix
  have live := translate_live ord hm ix hx
  let T := unitTranslate e d D m X
  let S := unitTranslate e d D m Y
  let V := principalQuotient E d T S
  ipra_rcases principal_quotient base it (norm_nonzero ord.andE₁ live)
    (translate_integer D m ie iy) mem as ⟨iv,eq⟩
  have step : Γ ⊢[PRAAx] matEq (algMul E d T (matSub V e d one)) (matSub Y X d one) d one := by
    change Γ ⊢[PRAAx] matEq (algMul E d T V) S d one at eq
    unfold T S unitTranslate at eq
    unfold T unitTranslate
    ipra_alg_expr c with [eq]
    linear_combination eq
  have iu := integer_add iv (integer_neg ie)
  have delta := height_congr (integer_product base it iu) (integer_add iy (integer_neg ix)) step
  have bound := le_trans (height_sub iy ix) (add_le_add₂ hy hx)
  have small := le_congr delta.eqSymm (by ipra_ring : Γ ⊢[PRAAx] m + m ≐ two * m) bound
  have hz := translate_small_product ord hm ix hx iu small
  have unit := matEq_of_matSub_zero (vecZero_matEq hz)
  have same : Γ ⊢[PRAAx] matEq T S d one := by
    change Γ ⊢[PRAAx] matEq (algMul E d T V) S d one at eq
    change Γ ⊢[PRAAx] matEq V e d one at unit
    ipra_alg_expr c with [eq,unit]
    linear_combination eq - RationalAlgebraQuotient.view c T * unit
  exact matAdd_cancel_right same

#print axioms translate_rigid

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
