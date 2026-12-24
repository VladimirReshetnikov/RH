import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraRing

/-! # Polynomial arithmetic on coded columns of a commutative algebra

`ipra_alg_expr c` proves a polynomial identity by ring normalization,
where c derives the commutative algebra laws. With hypotheses, use
`ipra_alg_expr c with [h, k]` to translate the goal and the two
matrix equalities together, then use `rw` or `linear_combination`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalAlgebraQuotient

open_ipra
open RationalBlockTriangular (matAdd matNeg zeroMat)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra (matEq_trans matMul_congr_left matMul_id_left)
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixTraceAndProjectors (matSub)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep regRep_scale isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
variable (c : Γ ⊢[PRAAx] isCommRatAlg E e d)

theorem view_zero : view c (zeroMat d one) = 0 := rfl
theorem view_add (X Y : PTm n) : view c (matAdd X Y d one) = view c X + view c Y := rfl
theorem view_neg (X : PTm n) : view c (matNeg X d one) = -view c X := rfl
theorem view_sub (X Y : PTm n) : view c (matSub X Y d one) = view c X - view c Y := rfl

def scalar (s : PTm n) : Element c := view c (scaleMat s e d one)

theorem view_scale (s X : PTm n) :
    view c (scaleMat s X d one) = scalar c s * view c X := by
  symm
  have unit := matEq_trans (matMul_congr_left X d d one (isRatAlg_leftUnit c.andE₁))
    (matMul_id_left X d one)
  exact sound c (matEq_trans (matMul_congr_left X d d one (regRep_scale s E d e))
    (matEq_trans (scaleMat_mul_right s (regRep E d e) X d d one)
      (scaleMat_congr_matEq (rationalEq_refl s) unit)))

macro "ipra_alg_expr " c:term:max " with " "[" hs:ident,+ "]" : tactic => do
  let names := hs.getElems
  let steps ← names.mapM fun h => `(tactic| have $h:ident := sound $c $h)
  `(tactic| (
    $steps:tactic*
    apply derive $c
    simp -failIfUnchanged only [view_mul, view_add, view_sub, view_neg, view_scale,
      view_zero, view_unit] at $names* ⊢))

macro "ipra_alg_expr " c:term:max : tactic =>
  `(tactic| (apply derive $c; simp -failIfUnchanged only [view_mul, view_add, view_sub, view_neg,
    view_scale, view_zero, view_unit] <;> ring1))

#print axioms view_scale

end LeanProofs.IPRA.Analysis.RationalAlgebraQuotient
