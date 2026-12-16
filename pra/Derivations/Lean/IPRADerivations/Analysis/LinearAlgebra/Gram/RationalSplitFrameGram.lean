import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFramePairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRows

/-! # The map induced on the middle quadratic space -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockPartitions (upper lower subst_upper subst_lower bot split_rows)
open RationalBlockTriangular (matEq_vcatMat matAdd_congr_matEq)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_zero integer_hcat integer_vcat)

variable {G H U A M p b : PTm n}

open RationalBlockTriangular (matMul_zero_left matMul_zero_right transpose_zeroMat
  matAdd_zero_left matAdd_zero_right)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor metricGram_id_basis)

def firstBlock (U X p b t : PTm n) :=
  let q := p+(b+p)
  matMul (upper p (b+p)) (matMul U X q q t) p q t

ipra_subst firstBlock [subst_matMul,subst_upper]

theorem fixed_image (R X J t : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric H p b) (p+(b+p)) (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p) :
    let q := p+(b+p)
    let V := stack R X J p b t
    Γ ⊢[PRAAx] matEq (matMul U V q q t)
      (stack (firstBlock U V p b t) (matMul (midOut p b) (matMul U V q q t) b q t) J p b t) q t := by
  intro q V
  have row := project_rows (Γ := Γ) (matMul U V q q t) p b t
  exact matEq_trans row (matEq_vcatMat (matEq_refl _ p t)
    (matEq_vcatMat (matEq_refl _ b t) (fixed_foot iso fix row)))

theorem gram_zero_last (G R X p b t : PTm n) :
    Γ ⊢[PRAAx] matEq
      (metricGram (metric G p b) (stack R X (zeroMat p t) p b t) (p+(b+p)) t)
      (metricGram G X b t) t t := by
  refine matEq_trans (gram G R X _ p b t)
    (matEq_trans (matAdd_congr_matEq ?_ (matEq_refl _ t t)) (matAdd_zero_left _ t t))
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right t p t _)
    (matEq_trans (matMul_congr_left R t p t (transpose_zeroMat p t)) (matMul_zero_left t p t R)))
    (matAdd_zero_right _ t t)

theorem midBlock_gram
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric H p b) (p+(b+p)) (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p) :
    Γ ⊢[PRAAx] matEq (metricGram G (midBlock U p b) b b) H b b := by
  let q := p+(b+p)
  let X := bodyIn p b
  have body := fixed_image (zeroMat p b) (identityMat b) (zeroMat p b) b iso fix
  refine matEq_trans (matEq_symm (gram_zero_last G (firstBlock U X p b b) _ p b b)) ?_
  refine matEq_trans (metricGram_congr_matEq (matEq_refl _ q q) (matEq_symm body))
    (matEq_trans (metricGram_right_factor _ U X q q b) ?_)
  exact matEq_trans (metricGram_congr_matEq iso (matEq_refl X q b))
    (matEq_trans (gram_zero_last H _ _ p b b) (metricGram_id_basis H b))

#print axioms fixed_image
#print axioms midBlock_gram

end LeanProofs.IPRA.Analysis.RationalSplitColumn
