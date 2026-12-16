import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarGridPairing

/-! # Pair each free summand with its conjugate dual -/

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

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open RationalStarAlgebraTraceForm (regRep subst_regRep isStarAlg subst_isStarAlg
  algStar subst_algStar basisTraceGram basisTraceGram_adjoint_regRep algStar_invol regRep_congr_matEq)
open RationalKroneckerProduct (matKron_congr_matEq transpose_matKron)
open RationalBlockTriangular (transpose_identityMat)
variable {a N H : PTm n}

private theorem action_transpose (W N h : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blockMetric W N h) (N*h) (N*h))
      (blockMetric (transpose W h h) N h) (N*h) (N*h) :=
  matEq_trans (transpose_matKron _ W N N h h)
    (matKron_congr_matEq (transpose_identityMat N) (matEq_refl _ h h))

private theorem pairing_at
    (d : Γ ⊢[PRAAx] dualActions H (evaluator E N h) C (N*h) h)
    (ok : Γ ⊢[PRAAx] pairsRegular E C L h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] respectsAt H (evaluator E N h) (blockMetric L N h) (N*h) (N*h) h (stdCol h j) := by
  let z := stdCol h j
  let w := algStar C h z
  let p := N*h
  let M := blockMetric L N h
  let R := regRep E h z
  let S := transpose (regRep E h w) h h
  have dual := matEq_trans (dualActions_basis d hj)
    (matEq_trans (transpose_congr_matEq (evaluator_vector E N h w))
      (action_transpose _ N h))
  refine matEq_trans (matMul_congr_right M p p p (evaluator_vector E N h z))
    (matEq_trans (scalar_product L R N h) ?_)
  exact matEq_trans (matKron_congr_matEq (matEq_refl _ N N) (pairsRegular_at ok hj))
    (matEq_symm (matEq_trans (matMul_congr_left M p p p dual) (scalar_product S L N h)))

theorem respects_pairing
    (d : Γ ⊢[PRAAx] dualActions H (evaluator E N h) C (N*h) h)
    (ok : Γ ⊢[PRAAx] pairsRegular E C L h) :
    Γ ⊢[PRAAx] respectsRect H (evaluator E N h) (blockMetric L N h) (N*h) (N*h) h := by
  apply respectsRect_of_basis
  unfold respectsBasis
  ipra_enter [hj] with [d,ok] using [subst_dualActions,subst_evaluator,subst_pairsRegular,
    subst_respectsAt,subst_blockMetric,subst_stdCol]
  exact pairing_at d ok hj

#print axioms respects_pairing

end LeanProofs.IPRA.Analysis.RationalSplitColumn
