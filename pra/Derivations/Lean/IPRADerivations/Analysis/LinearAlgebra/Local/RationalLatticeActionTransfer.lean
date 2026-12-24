import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Transporting an integral action between lattices

If the columns of LB and bA span the same lattice, the two
inclusion maps carry an action on A to one on LB. A nonsingular
L commuting with the action then gives the same action on B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d L G A B U V b T : PTm n}

def transferredAction (d U T V : PTm n) := matMul U (matMul T V d d d) d d d

ipra_subst transferredAction [subst_matMul]

theorem sameLattice_action (span : Γ ⊢[PRAAx] sameLattice B A d U V)
    (it : Γ ⊢[PRAAx] integerRect T d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A T d d d) (matMul G A d d d) d d) :
    Γ ⊢[PRAAx] integerRect (transferredAction d U T V) d d ⋏
      matEq (matMul B (transferredAction d U T V) d d d) (matMul G B d d d) d d := by
  unfold sameLattice at span
  ipra_rcases span as ⟨iu,iv,f,g⟩
  refine .andI (integer_mul iu (integer_mul it iv)) ?_
  exact ipra_chain matEq_trans [
    matMul_replace_left (matMul T V d d d) d f,
    matMul_replace_left V d eq,
    matMul_replace_right G d g]

theorem action_transfer (nz : Γ ⊢[PRAAx] le one (weight L d))
    (comm : Γ ⊢[PRAAx] matEq (matMul L G d d d) (matMul G L d d d) d d)
    (span : Γ ⊢[PRAAx] sameLattice (matMul L B d d d) (scaleMat (natCode b) A d d) d U V)
    (it : Γ ⊢[PRAAx] integerRect T d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A T d d d) (matMul G A d d d) d d) :
    Γ ⊢[PRAAx] integerRect (transferredAction d U T V) d d ⋏
      matEq (matMul B (transferredAction d U T V) d d d) (matMul G B d d d) d d := by
  have h := sameLattice_action (G := G) span it (ipra_chain matEq_trans [
    scaleMat_mul_right (natCode b) A T d d d,
    scaleMat_congr_matEq (rationalEq_refl (natCode b)) eq,
    matEq_symm (scaleMat_mul_left (natCode b) G A d d d)])
  refine .andI h.andE₁ (RationalKernelProduct.cancel_left (G := L) (m := d) nz ?_)
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc L B (transferredAction d U T V) d d d d),
    h.andE₂,
    matMul_replace_left B d (matEq_symm comm),
    matMul_assoc L G B d d d d]

#print axioms subst_transferredAction
#print axioms sameLattice_action
#print axioms action_transfer

end LeanProofs.IPRA.Analysis.RationalCosetCode
