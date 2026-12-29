import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Constructing transfer maps on the ranges of two sums

Let A and B be inverse on the respective ranges of S and T.
When T acts by r on B S and S acts by r on A T, the two transfer
maps (A T)/r and B S have products S and T. The maps A and B
need no prescribed values outside those ranges. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 13200

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalCyclicAction (commutes)
open RationalDivision (reciprocal subst_reciprocal rationalEq_refl)
open RationalMatrixAlgebra
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalNaturalScaling (divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S T A B d r X Y : PTm n}

def transfer (r A T d : PTm n) := scaleMat (reciprocal (natCode r)) (matMul A T d d d) d d

ipra_subst transfer [subst_scaleMat,subst_reciprocal,subst_natCode,subst_matMul]

theorem transfer.product (hr : Γ ⊢[PRAAx] le one r)
    (fixed : Γ ⊢[PRAAx] matEq (matMul T (matMul B S d d d) d d d)
      (scaleMat (natCode r) (matMul B S d d d) d d) d d)
    (inv : Γ ⊢[PRAAx] matEq (matMul A (matMul B S d d d) d d d) S d d) :
    Γ ⊢[PRAAx] matEq (matMul (transfer r A T d) (matMul B S d d d) d d d) S d d := by
  let U := matMul B S d d d
  have f := matEq_trans (matMul_assoc (Γ := Γ) A T U d d d d)
    (matEq_trans (matMul_congr_right A d d d fixed) (scaleMat_mul_left (natCode r) A U d d d))
  exact ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) f,divide_scale _ _ _ _ hr,inv]

theorem transfer.reverse (hr : Γ ⊢[PRAAx] le one r)
    (fixed : Γ ⊢[PRAAx] matEq (matMul S (matMul A T d d d) d d d)
      (scaleMat (natCode r) (matMul A T d d d) d d) d d)
    (inv : Γ ⊢[PRAAx] matEq (matMul B (matMul A T d d d) d d d) T d d) :
    Γ ⊢[PRAAx] matEq (matMul (matMul B S d d d) (transfer r A T d) d d d) T d d :=
  ipra_chain matEq_trans [scaleMat_mul_left _ _ _ _ _ _,
    matEq_symm (scaleMat_mul_right _ _ _ _ _ _),transfer.product hr fixed inv]

theorem transfer.intertwine (r : PTm n)
    (comm : Γ ⊢[PRAAx] commutes Y T d)
    (link : Γ ⊢[PRAAx] matEq (matMul X (matMul A T d d d) d d d)
      (matMul A (matMul Y T d d d) d d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul X (transfer r A T d) d d d) (matMul (transfer r A T d) Y d d d) d d := by
  have e := matEq_trans link (matEq_trans (matMul_congr_right A d d d comm)
    (matEq_symm (matMul_assoc A T Y d d d d)))
  exact ipra_chain matEq_trans [scaleMat_mul_left _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) e,matEq_symm (scaleMat_mul_right _ _ _ _ _ _)]

#print axioms transfer.product
#print axioms transfer.reverse
#print axioms transfer.intertwine

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
