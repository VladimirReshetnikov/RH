import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric

/-! # Pairings with lifted columns and graphs in a block diagonal metric -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat transpose_zeroMat transpose_identityMat
  matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lift (X b p q : PTm n) := vcatMat X (zeroMat q p) b q p
def graph (P b q : PTm n) := vcatMat P (identityMat q) b q q

ipra_subst lift [subst_vcatMat,subst_zeroMat]
ipra_subst graph [subst_vcatMat,subst_identityMat]

theorem lift_left (J C X Y S b q p m : PTm n) :
    Γ ⊢[PRAAx] matEq (cross (blockDiagMat J C b q) (lift X b p q)
      (vcatMat Y S b q m) (b+q) p m) (cross J X Y b p m) p m := by
  have z := matEq_trans (matMul_assoc (Γ := Γ) (transpose (zeroMat q p) q p) C S p q q m)
    (matEq_trans (matMul_congr_left _ p q m (transpose_zeroMat q p)) (matMul_zero_left p q m _))
  exact matEq_trans (cross_vcat J C X (zeroMat q p) Y S b q p m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ p m) z) (matAdd_zero_right _ p m))

theorem graph_left (J C P Y S b q m : PTm n) :
    Γ ⊢[PRAAx] matEq (cross (blockDiagMat J C b q) (graph P b q)
      (vcatMat Y S b q m) (b+q) q m)
      (matAdd (cross J P Y b q m) (matMul C S q q m) q m) q m := by
  have id := matEq_trans (matMul_congr_left C q q q (transpose_identityMat (Γ := Γ) q))
    (matMul_id_left C q q)
  exact matEq_trans (cross_vcat J C P (identityMat q) Y S b q q m)
    (matAdd_congr_matEq (matEq_refl _ q m) (matMul_congr_left S q q m id))

theorem graph_zero (J C P b q : PTm n) :
    Γ ⊢[PRAAx] matEq (cross (blockDiagMat J C b q) (graph P b q)
      (graph (zeroMat b q) b q) (b+q) q q) C q q :=
  matEq_trans (graph_left J C P (zeroMat b q) (identityMat q) b q q)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right q b q _) (matMul_id_right C q q))
      (matAdd_zero_left C q q))

#print axioms lift_left
#print axioms graph_left
#print axioms graph_zero

end LeanProofs.IPRA.Analysis.RationalBorderMetric
