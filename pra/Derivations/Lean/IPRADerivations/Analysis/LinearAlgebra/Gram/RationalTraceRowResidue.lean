import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRowPadding
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedMatrix

/-! # One row congruence for a whole matrix residue class

A common code at level q p gives a displacement by q after
projection through any integral matrix. Read the displacement
from the quotient, without cancelling either modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLatticeBox (rectKey rectQuotient rectQuotient_integer)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalSplitColumn (restore_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X Y h k f p q : PTm n} {a : EntryCongruence n}

def step (B Y X h k q p : PTm n) :=
  scaleMat (natCode p) (matMul B (rectQuotient (q*p) Y X k k) h k k) h k

theorem projected_step (hm : Γ ⊢[PRAAx] le one (q*p))
    (ix : Γ ⊢[PRAAx] integerMatrix X k) (iy : Γ ⊢[PRAAx] integerMatrix Y k)
    (ib : Γ ⊢[PRAAx] integerRect B h k)
    (eq : Γ ⊢[PRAAx] rectKey Y k k (q*p) ≐ rectKey X k k (q*p)) :
    let D := step B Y X h k q p
    Γ ⊢[PRAAx] integerRect D h k ⋏
      matEq (matMul B Y h k k) (matAdd (matMul B X h k k) (scaleMat (natCode q) D h k) h k) h k := by
  intro D
  have change := restore_reduction hm iy ix eq
  refine .andI (integer_scale p (integer_mul ib (rectQuotient_integer _ _ _ _ _))) ?_
  refine matEq_trans (matMul_congr_right B h k k change) (matEq_trans (matMul_add_right _ _ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) ?_))
  exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (matEq_symm (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply q p)) (matEq_refl _ _ _))))

theorem check_residue (dim : Γ ⊢[PRAAx] f+f ≐ h) (hm : Γ ⊢[PRAAx] le one (q*p))
    (ix : Γ ⊢[PRAAx] integerMatrix X k) (iy : Γ ⊢[PRAAx] integerMatrix Y k)
    (ib : Γ ⊢[PRAAx] integerRect B h k)
    (eq : Γ ⊢[PRAAx] rectKey Y k k (q*p) ≐ rectKey X k k (q*p))
    (ok : Γ ⊢[PRAAx] a.check (vcatMat (matMul B X h k k) B h h k) k (h+f) f q) :
    let D := step B Y X h k q p
    Γ ⊢[PRAAx] (a.shiftTop D k h f q).check (vcatMat (matMul B Y h k k) B h h k) k (h+f) f q := by
  have data := projected_step hm ix iy ib eq
  exact check_shiftTop dim ok data.andE₁ data.andE₂

#print axioms projected_step
#print axioms check_residue

end LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence
