import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShearInverse

/-! # Changing only the last rows of the complement

The frame includes all the pure border columns. Thus replacing
zero bottom rows by an arbitrary rational block is a shear. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular
open RationalColumnShear (add_hcat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_vcat (A B C D p q m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (vcatMat A B p q m) (vcatMat C D p q m) (p+q) m)
      (vcatMat (matAdd A C p m) (matAdd B D q m) p q m) (p+q) m := by
  have left := matEq_trans (transpose_matAdd (Γ := Γ) _ _ (p+q) m)
    (matEq_trans (matAdd_congr_matEq (transpose_vcatMat A B p q m) (transpose_vcatMat C D p q m))
      (add_hcat _ _ _ _ m p q))
  have right := matEq_trans (transpose_vcatMat (Γ := Γ) _ _ p q m)
    (matEq_hcatMat (transpose_matAdd A C p m) (transpose_matAdd B D q m))
  exact matEq_trans (matEq_symm (transpose_transpose _ (p+q) m))
    (matEq_trans (transpose_congr_matEq (matEq_trans left (matEq_symm right)))
      (transpose_transpose _ (p+q) m))

theorem shift (A V S b p q m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd
      (matMul (frame A b p q) (vcatMat (zeroMat p m) S p q m) (b+q) (p+q) m)
      (lift V b m q) (b+q) m) (vcatMat V S b q m) (b+q) m := by
  have pure := matEq_trans (matMul_vcat_left (Γ := Γ) (zeroMat b q) (identityMat q) S b q q m)
    (matEq_vcatMat (matMul_zero_left b q m S) (matMul_id_left S q m))
  have prod := matEq_trans (matMul_hcat_vcat (lift A b p q) _ _ S (b+q) p q m)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) pure) (matAdd_zero_left _ _ _))
  exact matEq_trans (matAdd_congr_matEq prod (matEq_refl _ _ _))
    (matEq_trans (add_vcat _ _ _ _ b q m)
      (matEq_vcatMat (matAdd_zero_left V b m) (matAdd_zero_right S q m)))

#print axioms shift

end LeanProofs.IPRA.Analysis.RationalBorderMetric
