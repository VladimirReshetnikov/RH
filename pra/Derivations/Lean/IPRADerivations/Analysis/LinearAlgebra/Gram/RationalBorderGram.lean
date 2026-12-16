import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # The Gram matrix after adding a block of graph coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matAdd matEq_hcatMat matEq_vcatMat matAdd_zero_left
  matAdd_zero_right matAdd_congr_matEq matMul_zero_left matMul_zero_right matMul_hcat_vcat
  matMul_vcat_left transpose_identityMat transpose_zeroMat)
open RationalBorderPairing (pairing_rows hcat_zero)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open private matEq_vcat_hcat_id_blockDiag from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Recover a matrix from the two coordinate projections of its rows. -/
theorem split_rows (X p q r : PTm n) :
    let U := hcatMat (identityMat p) (zeroMat p q) p p q
    let V := hcatMat (zeroMat q p) (identityMat q) q p q
    Γ ⊢[PRAAx] matEq X (vcatMat (matMul U X p (p+q) r) (matMul V X q (p+q) r) p q r) (p+q) r := by
  have unit := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q)
    (matEq_symm (matEq_vcat_hcat_id_blockDiag p q))
  exact matEq_trans (matEq_symm (matMul_id_left X (p+q) r))
    (matEq_trans (matMul_congr_left X (p+q) (p+q) r unit) (matMul_vcat_left _ _ X p q _ r))

theorem block_rows (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q)
      (vcatMat (hcatMat A (zeroMat p q) p p q) (hcatMat (zeroMat q p) B q p q) p q (p+q))
      (p+q) (p+q) := by
  refine matEq_trans (split_rows _ p q _) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_blockDiag _ _ A B p p q)
      (matEq_hcatMat (matMul_id_left A p p) (matMul_zero_left p q q B))
  exact matEq_trans (matMul_hcat_blockDiag _ _ A B q p q)
    (matEq_hcatMat (matMul_zero_left q p p A) (matMul_id_left B q q))

theorem interchange (A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (vcatMat A C p q r) (vcatMat B D p q s) (p+q) r s)
      (vcatMat (hcatMat A B p r s) (hcatMat C D q r s) p q (r+s)) (p+q) (r+s) := by
  have top (X Y m : PTm n) : Γ ⊢[PRAAx] matEq (matMul
      (hcatMat (identityMat p) (zeroMat p q) p p q) (vcatMat X Y p q m) p (p+q) m) X p m :=
    matEq_trans (matMul_hcat_vcat _ _ X Y p p q m)
      (matEq_trans (matAdd_congr_matEq (matMul_id_left X p m) (matMul_zero_left p q m Y))
        (matAdd_zero_right X p m))
  have bot (X Y m : PTm n) : Γ ⊢[PRAAx] matEq (matMul
      (hcatMat (zeroMat q p) (identityMat q) q p q) (vcatMat X Y p q m) q (p+q) m) Y q m :=
    matEq_trans (matMul_hcat_vcat _ _ X Y q p q m)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_left q p m X) (matMul_id_left Y q m))
        (matAdd_zero_left Y q m))
  refine matEq_trans (split_rows _ p q _) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ _ _ p _ r s) (matEq_hcatMat (top A C r) (top B D s))
  exact matEq_trans (matMul_hcat_right _ _ _ q _ r s) (matEq_hcatMat (bot A C r) (bot B D s))

theorem tail_gram (C p q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram C (hcatMat (zeroMat q p) (identityMat q) q p q) q (p+q))
      (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q) := by
  let V := hcatMat (zeroMat q p) (identityMat q) q p q
  have z := matEq_trans (matMul_congr_left C p q q (transpose_zeroMat (Γ := Γ) q p))
    (matMul_zero_left p q q C)
  have id := matEq_trans (matMul_congr_left C q q q (transpose_identityMat (Γ := Γ) q))
    (matMul_id_left C q q)
  refine matEq_trans (pairing_rows C _ _ V q p q (p+q))
    (matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (block_rows _ C p q)))
  · exact matEq_trans (matMul_congr_left V p q (p+q) z)
      (matEq_trans (matMul_zero_left p q _ V) (matEq_symm (hcat_zero p p q)))
  exact matEq_trans (matMul_congr_left V q q (p+q) id)
    (matEq_trans (matMul_hcat_right C _ _ q q p q)
      (matEq_hcatMat (matMul_zero_right q q p C) (matMul_id_right C q q)))

theorem border_gram (J C W P b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat J C b q)
      (hcatMat (lift W b p q) (graph P b q) (b+q) p q) (b+q) (p+q))
      (matAdd (metricGram J (hcatMat W P b p q) b (p+q))
        (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q)) (p+q) (p+q) := by
  have rows := interchange (Γ := Γ) W P (zeroMat q p) (identityMat q) b q p q
  have adj := matMul_congr_left (blockDiagMat J C b q) (p+q) (b+q) (b+q)
    (transpose_congr_matEq rows)
  refine matEq_trans (matMul_congr_left _ (p+q) (b+q) (p+q) adj) ?_
  refine matEq_trans (matMul_congr_right _ (p+q) (b+q) (p+q) rows) ?_
  exact matEq_trans (cross_vcat J C _ _ _ _ b q _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (tail_gram C p q))

#print axioms border_gram

end LeanProofs.IPRA.Analysis.RationalBorderMetric
