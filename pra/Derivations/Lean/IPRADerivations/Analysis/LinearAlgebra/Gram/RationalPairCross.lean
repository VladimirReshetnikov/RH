import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Reading pairings from a Gram matrix of two column families -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockMatrices (hcatMat subst_hcatMat subst_subMat)
open RationalBlockSchur (blk)
open RationalBlockTriangular (matEq_hcatMat)
open RationalBorderPairing (pairing_rows)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalDefect (matEq_subMat matEq_subMat_vcat_top matEq_subMat_vcat_bot)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricPairing (pairing subst_pairing)
open private matEq_subMat_hcat_left_gen matEq_subMat_hcat_right_gen from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y Z W b h : PTm n}

theorem pair_cross (H : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Y (hcatMat Z W b h h) b (two*h)) :
    Γ ⊢[PRAAx] matEq (blk (metricGram H Y b (two*h)) zero zero h) (pairing H Z Z b h) h h ⋏
      matEq (blk (metricGram H Y b (two*h)) zero one h) (pairing H Z W b h) h h ⋏
      matEq (blk (metricGram H Y b (two*h)) one one h) (pairing H W W b h) h h := by
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at eq using [subst_matEq,subst_hcatMat]
  unfold blk
  ipra_rw [dim,zero_mul h,one_mul h] using [subst_matEq,subst_subMat,subst_metricGram,subst_pairing]
  have gram := matEq_trans (metricGram_congr_matEq (matEq_refl H b b) eq)
    (matEq_trans (matMul_hcat_right _ Z W (h+h) b h h)
      (matEq_hcatMat (pairing_rows H Z W Z b h h h) (pairing_rows H Z W W b h h h)))
  have first : Γ ⊢[PRAAx] le (zero+h) (h+h) := add_le_add_right h (zero_le h)
  have last := le_refl (Γ := Γ) (h+h)
  refine .andI (matEq_trans (matEq_subMat first first gram) ?_)
    (.andI (matEq_trans (matEq_subMat first last gram) ?_) (matEq_trans (matEq_subMat last last gram) ?_))
  · exact matEq_trans (matEq_subMat_hcat_left_gen _ _ zero h (h+h) h h first)
      (matEq_subMat_vcat_top _ _ h h h)
  · exact matEq_trans (matEq_subMat_hcat_right_gen _ _ zero h (h+h) h h first)
      (matEq_subMat_vcat_top _ _ h h h)
  exact matEq_trans (matEq_subMat_hcat_right_gen _ _ h h (h+h) h h last)
    (matEq_subMat_vcat_bot _ _ h h h)

#print axioms pair_cross

end LeanProofs.IPRA.Analysis.RationalSelectedTests
