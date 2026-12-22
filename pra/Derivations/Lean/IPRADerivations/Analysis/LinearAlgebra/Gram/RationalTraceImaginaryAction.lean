import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealScalar

/-! # Recognize an imaginary unit from its multiplication matrix -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra

open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep algMul algStar isRatAlg isStarAlg algCoords_regRep
  isStarAlg_invol_C regRep_algStar regRep_algMul regRep_neg isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h i x y A : PTm n}

theorem equal_of_regular (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (same : Γ ⊢[PRAAx] matEq (regRep E h x) (regRep E h y) h h) :
    Γ ⊢[PRAAx] matEq x y h one :=
  ipra_chain matEq_trans with matEq_symm [← algCoords_regRep E a h x alg,
    matMul_congr_left a h h one same, algCoords_regRep E a h y alg]

theorem imaginary_of_action (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (act : Γ ⊢[PRAAx] matEq (regRep E h i) A h h)
    (sq : Γ ⊢[PRAAx] matEq (matMul A A h h h) (matNeg (identityMat h) h h) h h)
    (swap : Γ ⊢[PRAAx] matEq (matMul C A h h h) (matNeg (matMul A C h h h) h h) h h) :
    Γ ⊢[PRAAx] imaginary E a C h i := by
  have alg := star.andE₁.andE₁
  refine .andI (equal_of_regular alg ?_) (equal_of_regular alg ?_)
  · exact ipra_chain matEq_trans with matEq_symm [
      regRep_algMul E a h i i alg, matEq_matMul act act, sq,
      ← matNeg_congr_matEq (isRatAlg_leftUnit alg), ← regRep_neg E h a]
  · have cancel := ipra_chain matEq_trans [matMul_assoc A C C h h h h,
      matMul_congr_right A h h h (isStarAlg_invol_C star), matMul_id_right A h h]
    exact ipra_chain matEq_trans with matEq_symm [
      regRep_algStar E a C h i star, matMul_congr_right C h h h (matMul_congr_left C h h h act),
      ← matMul_assoc C A C h h h h, matMul_congr_left C h h h swap, matMul_neg_left _ C h h h,
      matNeg_congr_matEq cancel, ← matNeg_congr_matEq act, ← regRep_neg E h i]

#print axioms equal_of_regular
#print axioms imaginary_of_action

end LeanProofs.IPRA.Analysis.RationalCoupled
