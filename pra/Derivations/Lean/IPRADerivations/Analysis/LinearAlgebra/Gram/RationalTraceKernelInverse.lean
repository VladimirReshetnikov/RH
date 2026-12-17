import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive

/-! # A field-linear left inverse of the positive inclusion

The retained metric is positive, so the positive block of the
inclusion is nonsingular. Invert that block and ignore the final row. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_zero
  isBlockAlgMat_ratInv subst_isBlockAlgMat)
open RationalBlockMatrices (blockDiagMat hcatMat subst_blockDiagMat subst_hcatMat)
open RationalBlockRank (blockDiag_field hcat_field)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_hcat_vcat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_block integer_identity integer_border)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (trace_border trace_border_symmetric trace_border_positive border_linear)
open RationalMetricPairing (isometry_nonzero)
open RationalOrthogonalBasis (symmetric_congr_matEq positivePivots_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalStarAlgebraTraceForm (traceForm subst_traceForm isCommRatAlg)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h g E a : PTm n}

def retractPositive (P k h : PTm n) :=
  let p := k+h
  hcatMat (ratInv (blockDiagMat (identityMat k) P k h) p) (zeroMat p h) p p h

private theorem retract_at (s : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) (hn : Γ ⊢[PRAAx] le one N)
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (alg : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := s*h
    let p := k+h
    let O := retractPositive P k h
    let F := retainedForm N k h
    let J := traceForm T F (s+one) h
    Γ ⊢[PRAAx] isBlockAlgMat E a (s+one) (s+one) h F ⋏ integerMatrix F p ⋏
      isBlockAlgMat E a (s+one) (s+one+one) h O ⋏ symmetric J p ⋏ positivePivots J p ⋏
      matEq (matMul O (includePositive P k h) p (p+h) p) (identityMat p) p p := by
  intro k p O F J
  let B := blockDiagMat (identityMat k) P k h
  have dim : Γ ⊢[PRAAx] (s+one)*h ≐ k+h := by unfold k; ipra_ring
  have eq := RationalLocalJacobi.matEq_dim_congr dim dim (trace_border (Γ := Γ) T N s h)
  have sym := trace_border_symmetric N s st
  ipra_rw [dim] at sym using [subst_symmetric]
  have sj := symmetric_congr_matEq eq sym
  have pj := positivePivots_congr_matEq eq (trace_border_positive s hn st pt)
  have nz := isometry_nonzero (symmetric_positive_nonzero J p sj pj) (last_similarity s norm)
  have lin := blockDiag_field (isBlockAlgMat_id E a s h comm.andE₁) alg
  ipra_rw [one_mul h] at lin using [subst_isBlockAlgMat,subst_blockDiagMat]
  have inv := ratInv_mul_left B p nz
  ipra_rw [←dim] at nz using [RationalPrimeValuation.subst_nonzero,
    RationalScalarDeterminantGaussianEmbedding.subst_determinant]
  have linear := hcat_field (isBlockAlgMat_ratInv comm lin nz) (isBlockAlgMat_zero E a (s+one) one h)
  ipra_rw [dim,one_mul h] at linear using [subst_isBlockAlgMat,subst_hcatMat,
    RationalPositiveDefiniteInverse.subst_ratInv,subst_zeroMat]
  refine .andI (border_linear N s comm.andE₁) (.andI (integer_block (integer_identity k)
    (integer_border N h)) (.andI linear (.andI sj (.andI pj ?_))))
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ p p h p)
    (matEq_trans (matAdd_congr_matEq inv (matMul_zero_right p h p _)) (matAdd_zero_right _ p p))

theorem retract_positive (rank : Γ ⊢[PRAAx] le one g)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) (hn : Γ ⊢[PRAAx] le one N)
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (alg : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := monus g one*h
    let p := g*h
    let O := retractPositive P k h
    let F := retainedForm N k h
    let J := traceForm T F g h
    Γ ⊢[PRAAx] isBlockAlgMat E a g g h F ⋏ integerMatrix F p ⋏
      isBlockAlgMat E a g (g+one) h O ⋏ symmetric J p ⋏ positivePivots J p ⋏
      matEq (matMul O (includePositive P k h) p ((g+one)*h) p) (identityMat p) p p := by
  intro k p O F J
  let s := monus g one
  have eq : Γ ⊢[PRAAx] g ≐ s+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] g*h ≐ k+h := (congrMul eq (.eqRefl h)).eqTrans (by unfold k s; ipra_ring)
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  dsimp only [p,J]
  ipra_rw [dim,pos,eq] using [subst_isBlockAlgMat,subst_integerMatrix,subst_symmetric,
    subst_positivePivots,subst_matEq,subst_identityMat,subst_matMul,subst_traceForm]
  exact retract_at s comm hn st pt alg norm

#print axioms retract_positive

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
