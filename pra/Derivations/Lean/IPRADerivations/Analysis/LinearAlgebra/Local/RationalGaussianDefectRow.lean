import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # A row representing a signed linear combination of three evaluations -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (represents)
open RationalBlockTriangular (matAdd matAdd_at)
open RationalIntegerNormalization (integerCode)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalIntegralRepresentation (integer_product)
open RationalMatrixAlgebra (matEq matEq_at matMul)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalRepresentationOrder (represents_of_rationalEq)
open RationalRepresentations (represents_multiply scalar_add_same scalar_congr)
open RationalSignedInteger (represents_one)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def defectRow (A U V E d Q X : PTm n) (a b : ZT n) :=
  matAdd (scaleMat (integerCode (ZT.ofNat Q)) (matMul A (regRep E d X) one d d) one d)
    (matAdd (scaleMat (integerCode a) U one d) (scaleMat (integerCode b) V one d) one d)
    one d

private theorem represents_scale_cell (c : ZT n) {R : PTm n} {u : ZT n}
    (h : Γ ⊢[PRAAx] represents (cell R zero zero) u one) :
    Γ ⊢[PRAAx] represents (cell (scaleMat (integerCode c) R one one) zero zero) (c*u) one :=
  scalar_congr (scaleMat_at (integerCode c) R one one zero zero (le_refl one) (le_refl one)).eqSymm
    (ZT.derive rfl) (one_mul one)
    (represents_multiply _ _ _ _ _ _ (represents_one c) h)

private theorem represents_sum_cell {R S : PTm n} {u v : ZT n}
    (h : Γ ⊢[PRAAx] represents (cell R zero zero) u one)
    (k : Γ ⊢[PRAAx] represents (cell S zero zero) v one) :
    Γ ⊢[PRAAx] represents (cell (matAdd R S one one) zero zero) (u+v) one :=
  scalar_congr (matAdd_at R S one one zero zero (le_refl one) (le_refl one)).eqSymm
    (ZT.derive rfl) (.eqRefl one) (scalar_add_same _ _ _ _ one (le_refl one) h k)

theorem represents_defectRow (Q : PTm n) (a b : ZT n) {E d A U V X Y : PTm n}
    (base : Γ ⊢[PRAAx] integerBasis E d) (ia : Γ ⊢[PRAAx] integerRect A one d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] represents (dot (defectRow A U V E d Q X a b) d Y)
      (ZT.ofNat Q * value A d (algMul E d X Y) + (a * value U d Y + b * value V d Y)) one := by
  have eq : Γ ⊢[PRAAx] matEq (matMul (defectRow A U V E d Q X a b) Y one d one)
      (matAdd (scaleMat (integerCode (ZT.ofNat Q)) (matMul A (algMul E d X Y) one d one) one one)
        (matAdd (scaleMat (integerCode a) (matMul U Y one d one) one one)
          (scaleMat (integerCode b) (matMul V Y one d one) one one) one one) one one)
      one one := by
    unfold defectRow algMul
    ipra_mat_expr
  refine represents_of_rationalEq (matEq_at eq (i := zero) (j := zero) (le_refl one) (le_refl one)) ?_
  refine represents_sum_cell (represents_scale_cell (ZT.ofNat Q) ?_)
    (represents_sum_cell (represents_scale_cell a ?_) (represents_scale_cell b ?_))
  · exact represents_dot ia (integer_product base ix iy)
  · exact represents_dot iu iy
  · exact represents_dot iv iy

#print axioms represents_defectRow

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
