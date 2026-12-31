import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramTransition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # The trace of one regular diagonal block reads the energy of one column

The first basis vector represents the algebra unit. If G is a regular
block matrix, the first diagonal entry of H Gⱼⱼ is the trace of Gⱼⱼ.
For G = A† A this is the squared length of A eⱼₕ. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at isBlockAlgMat_matMul
  isBlockAlgMat_congr_matEq isBlockAlgMat_starAdjoint)
open RationalBlockSchur (blk)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm quadForm_congr_vec)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h u v G A j : PTm n}

def unitEnergy (H A u v h j : PTm n) :=
  quadForm (blockMetric H u h) (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one) (u*h)

ipra_subst unitEnergy [subst_quadForm,subst_blockMetric,subst_matMul,subst_stdCol]

theorem trace_at_unit (star : Γ ⊢[PRAAx] isStarAlg E a C h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] rationalEq (matTrace (blk G j j h) h)
      (cell (traceForm (basisTraceGram E C h) G v h) (j*h) (j*h)) := by
  have e : Γ ⊢[PRAAx] matEq (entry E zero) (identityMat h) h h :=
    ipra_chain matEq_trans [
      matEq_symm (regRep_stdCol E h zero hh),
      regRep_congr_matEq (matEq_symm unit),
      isRatAlg_leftUnit star.andE₁.andE₁]
  have c : Γ ⊢[PRAAx] matEq (regRep E h (colOfMat C zero h)) (identityMat h) h h :=
    ipra_chain matEq_trans [
      matEq_symm (isStarAlg_conj_at star (k := zero) hh),
      matMul_congr_right C h h h (matMul_congr_left C h h h e),
      matMul_congr_right C h h h (matMul_id_left C h h),
      isStarAlg_invol_C star]
  have r := isBlockAlgMat_at reg hj hj
  unfold inRegAlg at r
  have z := traceForm_entry_eq_trace E a C G v h j j zero zero _ star hj hj hh hh r
  apply rationalEq_symm
  exact ipra_chain rationalEq_trans [
    rationalEq_of_eq (cell_congr (.eqRefl _) (add_zero _).eqSymm (add_zero _).eqSymm),
    z, rationalEq_of_eq (matTrace_congr_matEq (ipra_chain matEq_trans [
      matEq_matMul c (matEq_matMul (matEq_symm r) e),
      matMul_id_left _ _ _, matMul_id_right _ _ _]))]

/-- A rectangular matrix may have different numbers of input and output blocks. -/
theorem gram_trace_at_unit (star : Γ ⊢[PRAAx] isStarAlg E a C h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hj : Γ ⊢[PRAAx] lt j v) :
    let H := basisTraceGram E C h
    let G := gramOp (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h)
    Γ ⊢[PRAAx] rationalEq (matTrace (blk G j j h) h) (unitEnergy H A u v h j) := by
  intro H G
  have r : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G :=
    isBlockAlgMat_matMul star.andE₁.andE₁
      (isBlockAlgMat_congr_matEq (starAdjoint_eq_rectMetricAdjoint _ _ _ _ _ nz)
        (isBlockAlgMat_starAdjoint star nz reg)) reg
  have eq := gramOp_form (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h)
    (determinant_blockMetric_nonzero v nz)
  have k : Γ ⊢[PRAAx] lt (j*h) (v*h) :=
    lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hj hh)
  exact ipra_chain rationalEq_trans [
    trace_at_unit star hh unit r hj, rationalEq_symm (matEq_at eq k k),
    metricGram_diag_eq_quadForm (blockMetric H u h) A (u*h) (v*h) (j*h) k,
    rationalEq_symm (quadForm_congr_vec (matMul_stdCol A (u*h) (v*h) (j*h) k))]

#print axioms trace_at_unit
#print axioms gram_trace_at_unit

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
