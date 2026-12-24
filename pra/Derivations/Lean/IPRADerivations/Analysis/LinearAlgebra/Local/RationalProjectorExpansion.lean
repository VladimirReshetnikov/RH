import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorShift

/-! # Pair and triple products of shifted squares

Taking S = I gives the pair with zero offset. For commuting A and D
the product of their shifted squares has the same form with V = AD.
The remaining offset depends on the three projector defects and the
product of the complements of A and D. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open RationalBlockTriangular (zeroMat matAdd subst_matAdd matAdd_congr_matEq)
open RationalIntegralBlocks (integerRect integer_mul integer_add)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D V m : PTm n}

def combined (q A D m : PTm n) :=
  matAdd (matMul A A m m m) (shiftedSquare q D m) m m

ipra_subst combined [subst_matAdd,subst_matMul,subst_shiftedSquare]

theorem combined_integer (q : PTm n) (ia : Γ ⊢[PRAAx] integerRect A m m)
    (id : Γ ⊢[PRAAx] integerRect D m m) :
    Γ ⊢[PRAAx] integerRect (combined q A D m) m m :=
  integer_add (integer_mul ia ia) (shiftedSquare_integer q id)

theorem pair_offset (V m : PTm n) :
    Γ ⊢[PRAAx] matEq (offset V (identityMat m) m) (zeroMat m m) m m := by
  unfold offset
  ipra_mat_expr

theorem combined_product (q : PTm n)
    (comm : Γ ⊢[PRAAx] matEq (matMul D A m m m) (matMul A D m m m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] matEq (matMul (shiftedSquare q A m) (shiftedSquare q D m) m m m)
      (shifted q V (combined q A D m) m) m m := by
  unfold combined shiftedSquare shifted
  refine matEq_trans ?_ (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_matMul eq eq))
  ipra_mat_expr [comm]

theorem combined_offset (q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] matEq (offset V (combined q A D m) m)
      (matAdd (defect V m)
        (matMul (matSub (scaleMat (natCode q) (identityMat m) m m)
          (matAdd (matAdd (defect A m) (defect D m) m m)
            (matMul (complement A m) (complement D m) m m m) m m) m m)
          (complement V m) m m m) m m) m m := by
  unfold offset combined shiftedSquare shifted defect complement
  ipra_mat_expr [matEq_symm eq]

#print axioms subst_combined
#print axioms combined_integer
#print axioms pair_offset
#print axioms combined_product
#print axioms combined_offset

end LeanProofs.IPRA.Analysis.RationalResidueProjector
