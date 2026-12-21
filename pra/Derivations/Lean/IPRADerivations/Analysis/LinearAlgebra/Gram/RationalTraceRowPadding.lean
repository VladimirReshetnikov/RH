import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAssociativity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRowDisplacement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack

/-! # A congruence on four row blocks after changing the first two -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular
open RationalCongruenceStack (scale_vcat)
open RationalIntegralBlocks (integerRect integer_vcat integer_zero)
open RationalLocalInversion (scaleMat scaleMat_eq_mul_left)
open RationalBlockPartitions (matAdd_vcatMat vcatMat_assoc vcatMat_zeroMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h f q k X Y B D : PTm n} {a : EntryCongruence n}

def shiftTop (a : EntryCongruence n) (D k h f q : PTm n) :=
  a.displaced (vcatMat D (zeroMat f k) h f k) k (h+f) f q

private theorem pad_shift (D k q : PTm n) (dim : Γ ⊢[PRAAx] f+f ≐ h) :
    Γ ⊢[PRAAx] matEq
      (vcatMat (scaleMat (natCode q) (vcatMat D (zeroMat f k) h f k) (h+f) k)
        (zeroMat f k) (h+f) f k)
      (vcatMat (scaleMat (natCode q) D h k) (zeroMat h k) h h k) (h+f+f) k := by
  have zero : Γ ⊢[PRAAx] matEq (scaleMat (natCode q) (zeroMat f k) f k) (zeroMat f k) f k :=
    matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _)
  have lower := matEq_trans (scale_vcat (Γ := Γ) (natCode q) D (zeroMat f k) h f k)
    (matEq_vcatMat (matEq_refl _ _ _) zero)
  refine matEq_trans (matEq_vcatMat lower (matEq_refl _ _ _))
    (matEq_trans (vcatMat_assoc _ _ _ _ _ _ _) ?_)
  have eq := matEq_vcatMat (matEq_refl (Γ := Γ) (scaleMat (natCode q) D h k) h k)
    (vcatMat_zeroMat f f k)
  ipra_rw [add_assoc h f f] using [subst_matEq]
  have rhs : Γ ⊢[PRAAx] matEq
      (vcatMat (scaleMat (natCode q) D h k) (zeroMat (f+f) k) h (f+f) k)
      (vcatMat (scaleMat (natCode q) D h k) (zeroMat h k) h h k) (h+(f+f)) k := by
    ipra_rw [dim] using [subst_matEq,subst_vcatMat,subst_zeroMat]
    exact matEq_refl _ _ _
  exact matEq_trans eq rhs

theorem check_shiftTop (dim : Γ ⊢[PRAAx] f+f ≐ h)
    (ok : Γ ⊢[PRAAx] a.check (vcatMat X B h h k) k (h+f) f q)
    (int : Γ ⊢[PRAAx] integerRect D h k)
    (move : Γ ⊢[PRAAx] matEq Y (matAdd X (scaleMat (natCode q) D h k) h k) h k) :
    Γ ⊢[PRAAx] (a.shiftTop D k h f q).check (vcatMat Y B h h k) k (h+f) f q := by
  refine check_displaced ok (integer_vcat int (integer_zero f k)) (matEq_symm ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (pad_shift D k q dim)) ?_
  ipra_rw [add_assoc h f f,dim] using [subst_matEq,subst_matAdd]
  exact matEq_trans (matAdd_vcatMat _ _ _ _ _ _ _)
    (matEq_vcatMat (matEq_symm move) (matAdd_zero_right _ _ _))

#print axioms check_shiftTop

end LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence
