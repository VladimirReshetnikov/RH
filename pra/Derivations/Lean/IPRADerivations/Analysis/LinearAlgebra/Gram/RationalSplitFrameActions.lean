import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameInputs

/-! # Images of the three coordinate inclusions under a split shear -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat matNeg matEq_vcatMat matMul_zero_right
  matAdd_zero_left matAdd_neg_cancel)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shear_head (D C B p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b) (headIn p b) q q p) (headIn p b) q p :=
  shear_fixes C B (identityMat p) (matMul_zero_right p b p D)

theorem shear_body (D C B p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b) (bodyIn p b) q q b)
      (stack D (identityMat b) (zeroMat p b) p b b) q b := by
  refine matEq_trans (action D C B _ _ _ p b b)
    (matEq_vcatMat ?_ (matEq_vcatMat ?_ (matEq_refl _ p b)))
  · exact matEq_trans (matAdd_zero_left _ p b)
      (matEq_trans (matSub_congr_matEq (matMul_id_right D p b) (matMul_zero_right p p b C))
        (matSub_zero_right D p b))
  exact matEq_trans (matSub_congr_matEq (matEq_refl _ b b) (matMul_zero_right b p b B))
    (matSub_zero_right _ b b)

private theorem recover_neg (A m p : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (zeroMat m p)
      (matMul (matNeg A m p) (identityMat p) m p p) m p) A m p :=
  matEq_trans (matSub_congr_matEq (matEq_refl _ m p) (matMul_id_right _ m p))
    (matEq_trans (matAdd_zero_left _ m p)
      (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel A m p))))

theorem shear_foot (D K E p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (shear D (matNeg K p p) (matNeg E b p) p b) (footIn p b) q q p)
      (stack K E (identityMat p) p b p) q p := by
  refine matEq_trans (action D _ _ _ _ _ p b p)
    (matEq_vcatMat ?_ (matEq_vcatMat (recover_neg E b p) (matEq_refl _ p p)))
  exact matEq_trans (matAdd_zero_left _ p p)
    (matEq_trans (matSub_congr_matEq (matMul_zero_right p b p D) (matEq_refl _ p p))
      (recover_neg K p p))

#print axioms shear_head
#print axioms shear_body
#print axioms shear_foot

end LeanProofs.IPRA.Analysis.RationalSplitColumn
