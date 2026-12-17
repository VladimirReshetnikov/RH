import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Inner products and bilinear forms on rectangular direct sums -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (interchange block_rows)
open RationalBlockTriangular (zeroMat transpose_vcatMat transpose_hcatMat transpose_zeroMat
  matEq_hcatMat matEq_vcatMat)
open RationalBorderPairing (hcat_zero vcat_zero)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y U V p q r s : PTm n}

theorem transpose_directSum (A B p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (directSum A B p q r s) (p+q) (r+s))
      (directSum (transpose A p r) (transpose B q s) r s p q) (r+s) (p+q) := by
  have left := matEq_trans (transpose_hcatMat (Γ := Γ) A (zeroMat p s) p r s)
    (matEq_vcatMat (matEq_refl _ _ _) (transpose_zeroMat p s))
  have right := matEq_trans (transpose_hcatMat (Γ := Γ) (zeroMat q r) B q r s)
    (matEq_vcatMat (transpose_zeroMat q r) (matEq_refl _ _ _))
  exact matEq_trans (transpose_vcatMat _ _ p q (r+s)) (matEq_trans
    (matEq_hcatMat left right) (interchange _ _ _ _ r s p q))

theorem directSum_zero (p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (directSum (zeroMat p r) (zeroMat q s) p q r s)
      (zeroMat (p+q) (r+s)) (p+q) (r+s) :=
  matEq_trans (matEq_vcatMat (hcat_zero p r s) (hcat_zero q r s)) (vcat_zero _ _ _)

theorem directSum_inner
    (a : Γ ⊢[PRAAx] matEq (matMul (transpose A p r) X r p r) U r r)
    (b : Γ ⊢[PRAAx] matEq (matMul (transpose B q s) Y s q s) V s s) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (directSum A B p q r s) (p+q) (r+s))
      (directSum X Y p q r s) (r+s) (p+q) (r+s)) (directSum U V r s r s) (r+s) (r+s) :=
  matEq_trans (matMul_congr_left _ _ _ _ (transpose_directSum A B p q r s))
    (directSum_product a b)

theorem directSum_pairing {G H : PTm n}
    (a : Γ ⊢[PRAAx] matEq (pairing G A X p r) U r r)
    (b : Γ ⊢[PRAAx] matEq (pairing H B Y q s) V s s) :
    Γ ⊢[PRAAx] matEq (pairing (blockDiagMat G H p q) (directSum A B p q r s)
      (directSum X Y p q r s) (p+q) (r+s)) (directSum U V r s r s) (r+s) (r+s) := by
  let D := directSum (transpose A p r) (transpose B q s) r s p q
  have left := matEq_trans (matMul_congr_left (blockDiagMat G H p q) (r+s) _ _
    (transpose_directSum (Γ := Γ) A B p q r s)) (matEq_trans
      (matMul_congr_right D _ _ _ (block_rows G H p q))
      (directSum_product (matEq_refl (matMul (transpose A p r) G r p p) r p)
        (matEq_refl (matMul (transpose B q s) H s q q) s q)))
  exact matEq_trans (matMul_congr_left _ _ _ _ left) (directSum_product a b)

#print axioms transpose_directSum
#print axioms directSum_zero
#print axioms directSum_inner
#print axioms directSum_pairing

end LeanProofs.IPRA.Analysis.RationalImageIntersection
