import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # An imaginary unit acts as a complex structure

The regular action squares to minus the identity. Conjugating
the scalar negates it, so the action anticommutes with star. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep isStarAlg algMul algStar subst_algMul subst_algStar
  regRep_algStar regRep_algMul regRep_neg regRep_congr_matEq isStarAlg_invol_C)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C i h : PTm n}

def imaginary (E a C h i : PTm n) :=
  matEq (algMul E h i i) (matNeg a h one) h one ⋏
    matEq (algStar C h i) (matNeg i h one) h one

ipra_subst imaginary [subst_matEq,subst_matNeg,subst_algMul,subst_algStar]

theorem imaginary_action (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hi : Γ ⊢[PRAAx] imaginary E a C h i) :
    let A := regRep E h i
    Γ ⊢[PRAAx] matEq (matMul A A h h h) (matNeg (identityMat h) h h) h h ⋏
      matEq (matMul C A h h h) (matNeg (matMul A C h h h) h h) h h := by
  intro A
  have alg := star.andE₁.andE₁
  refine .andI (matEq_trans (matEq_symm (regRep_algMul E a h i i alg)) ?_) ?_
  · exact matEq_trans (regRep_congr_matEq hi.andE₁)
      (matEq_trans (regRep_neg E h a) (matNeg_congr_matEq alg.andE₂.andE₁))
  have neg := matEq_trans (matEq_symm (regRep_algStar E a C h i star))
    (matEq_trans (regRep_congr_matEq hi.andE₂) (regRep_neg E h i))
  have cancel := matEq_trans (matMul_assoc A C C h h h h)
    (matEq_trans (matMul_congr_right A h h h (isStarAlg_invol_C star)) (matMul_id_right A h h))
  refine matEq_trans (matMul_congr_right C h h h (matEq_symm cancel)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc C _ C h h h h))
    (matEq_trans (matMul_congr_left C h h h neg) (matMul_neg_left A C h h h))

#print axioms imaginary_action

end LeanProofs.IPRA.Analysis.RationalCoupled
