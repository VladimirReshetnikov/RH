import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentDeterminant

/-! # Trace comparison for a product of two masked actions

Extend both factors by the identity on the complement of their summand.
Comparing projected traces through the ambient dimension gives equal
determinants for each factor. If the products are positive shifts of
idempotents, these determinant equalities determine the traces of the
corresponding products of projections. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (matAdd)
open RationalDivision (positive positive_nonzero rationalEq_refl rationalEq_add_congr
  rationalEq_subtract_congr rationalEq_symm rationalEq_trans)
open RationalIdempotentBasis (trace_eq_of_determinant_shift)
open RationalIndependentColumns (idempotent subst_idempotent product_idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c R R' S S' F F' M M' : PTm n}

theorem same_mask_traces
    (hF : Γ ⊢[PRAAx] idempotent F d) (hF' : Γ ⊢[PRAAx] idempotent F' d)
    (fr : Γ ⊢[PRAAx] commutes F R d) (fr' : Γ ⊢[PRAAx] commutes F' R' d)
    (fTrace : Γ ⊢[PRAAx] rationalEq (matTrace F d) (matTrace F' d))
    (rTraces : Γ ⊢[PRAAx] sameProjectedTraces R F d R' F' d d) :
    Γ ⊢[PRAAx] sameTraces (mask R F d) (mask R' F' d) d := by
  unfold sameTraces
  ipra_enter [hi] with [hF,hF',fr,fr',fTrace,rTraces] using
    [subst_idempotent, subst_commutes, subst_matTrace, subst_rationalEq,
      subst_sameProjectedTraces, subst_power, subst_mask]
  exact rationalEq_congr (trace_power_mask _ hF fr).eqSymm (trace_power_mask _ hF' fr').eqSymm
    (rationalEq_add_congr (rationalEq_subtract_congr (rationalEq_refl _) fTrace)
      (projected_at rTraces hi))

/-- Equality of projected traces in degrees 0 through d suffices. -/
theorem determinant_mask_eq
    (hF : Γ ⊢[PRAAx] idempotent F d) (hF' : Γ ⊢[PRAAx] idempotent F' d)
    (fr : Γ ⊢[PRAAx] commutes F R d) (fr' : Γ ⊢[PRAAx] commutes F' R' d)
    (fTrace : Γ ⊢[PRAAx] rationalEq (matTrace F d) (matTrace F' d))
    (rTraces : Γ ⊢[PRAAx] sameProjectedTraces R F d R' F' d d) :
    Γ ⊢[PRAAx] rationalEq (determinant (mask R F d) d) (determinant (mask R' F' d) d) :=
  determinant_of_traces (same_mask_traces hF hF' fr fr' fTrace rTraces)

/-- For RS = I + cM and R'S' = I + cM', compare the two factors separately.
The positive degrees required for each factor are 1 through d. -/
theorem trace_eq_of_masked_products (hc : Γ ⊢[PRAAx] positive c)
    (hM : Γ ⊢[PRAAx] idempotent M d) (hM' : Γ ⊢[PRAAx] idempotent M' d)
    (hF : Γ ⊢[PRAAx] idempotent F d) (hF' : Γ ⊢[PRAAx] idempotent F' d)
    (fr : Γ ⊢[PRAAx] commutes F R d) (fr' : Γ ⊢[PRAAx] commutes F' R' d)
    (fs : Γ ⊢[PRAAx] commutes F S d) (fs' : Γ ⊢[PRAAx] commutes F' S' d)
    (rs : Γ ⊢[PRAAx] matEq (matMul R S d d d)
      (matAdd (identityMat d) (scaleMat c M d d) d d) d d)
    (rs' : Γ ⊢[PRAAx] matEq (matMul R' S' d d d)
      (matAdd (identityMat d) (scaleMat c M' d d) d d) d d)
    (fTrace : Γ ⊢[PRAAx] rationalEq (matTrace F d) (matTrace F' d))
    (rTraces : Γ ⊢[PRAAx] sameProjectedTraces R F d R' F' d d)
    (sTraces : Γ ⊢[PRAAx] sameProjectedTraces S F d S' F' d d) :
    Γ ⊢[PRAAx] matTrace (matMul M F d d d) d ≐ matTrace (matMul M' F' d d d) d := by
  have nz := positive_nonzero hc
  have q := product_idempotent hM hF (commute_of_shift nz (commute_mul fr fs) rs)
  have q' := product_idempotent hM' hF' (commute_of_shift nz (commute_mul fr' fs') rs')
  refine trace_eq_of_determinant_shift hc q q' ?_
  have dr := determinant_mask_eq hF hF' fr fr' fTrace rTraces
  have ds := determinant_mask_eq hF hF' fs fs' fTrace sTraces
  exact ipra_chain rationalEq_trans [
    determinant_of_factorization (mask_mul_shift hF fs rs) dr ds,
    rationalEq_symm (determinant_matMul (mask R' F' d) (mask S' F' d) d),
    determinant_congr_matEq _ _ _ (mask_mul_shift hF' fs' rs')]

#print axioms same_mask_traces
#print axioms determinant_mask_eq
#print axioms trace_eq_of_masked_products

end LeanProofs.IPRA.Analysis.RationalCyclicAction
