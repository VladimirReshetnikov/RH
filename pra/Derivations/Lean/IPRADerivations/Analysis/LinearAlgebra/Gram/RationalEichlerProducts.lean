import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerAction

/-! # Products against a fixed frame under a metric isometry -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)

variable {s q : PTm n}

theorem fixed_rows (iso : Γ ⊢[PRAAx] matEq (metricGram G U q q) G q q)
    (fix : Γ ⊢[PRAAx] matEq (matMul U S q q s) S q s) :
    Γ ⊢[PRAAx] matEq (matMul (dual G S q s) U s q q) (dual G S q s) s q := by
  let L := transpose S q s
  have row := matEq_trans (transpose_congr_matEq (matEq_symm fix)) (transpose_matMul U S q q s)
  have e := matEq_trans (matMul_congr_left G s q q row) (matMul_assoc L _ G s q q q)
  exact matEq_trans (matMul_congr_left U s q q e)
    (matEq_trans (matMul_assoc L _ U s q q q) (matMul_congr_right L s q q iso))

theorem fixed_products (X t : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U q q) G q q)
    (fix : Γ ⊢[PRAAx] matEq (matMul U S q q s) S q s) :
    Γ ⊢[PRAAx] matEq (matMul (dual G S q s) (matMul U X q q t) s q t)
      (matMul (dual G S q s) X s q t) s t :=
  matEq_trans (matEq_symm (matMul_assoc _ U X s q q t))
    (matMul_congr_left X s q t (fixed_rows iso fix))

theorem orthogonal_flip (sym : Γ ⊢[PRAAx] matEq (transpose G b b) G b b)
    (h : Γ ⊢[PRAAx] matEq (matMul (dual G A b t) E t b p) (zeroMat t p) t p) :
    Γ ⊢[PRAAx] matEq (matMul (dual G E b p) A p b t) (zeroMat p t) p t := by
  have adj := matEq_trans (transpose_dual (Γ := Γ) G A b t) (matMul_congr_left A b b t sym)
  have eq := matEq_trans (transpose_matMul _ E t b p)
    (matEq_trans (matMul_congr_right (transpose E b p) p b t adj)
      (matEq_symm (matMul_assoc _ G A p b b t)))
  exact matEq_trans (matEq_symm eq) (matEq_trans (transpose_congr_matEq h)
    (RationalBlockTriangular.transpose_zeroMat t p))

#print axioms fixed_products
#print axioms orthogonal_flip

end LeanProofs.IPRA.Analysis.RationalSplitColumn
