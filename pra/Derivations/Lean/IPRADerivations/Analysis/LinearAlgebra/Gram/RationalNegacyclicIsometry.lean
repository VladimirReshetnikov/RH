import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # The trace metric is invariant under signed cyclic shifts

Multiplication by the conjugate power is both the trace adjoint and
a left inverse. The endpoint at zero uses the negative wrap at h. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram basisTraceGram_adjoint_regRep
  stdCol matMul_stdCol regRep_congr_matEq regRep_stdCol)
open private matNeg_neg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {i h : PTm n}

def phaseMetric (h : PTm n) := basisTraceGram (basis h) (conjugation h) h

ipra_subst phaseMetric [subst_basisTraceGram,subst_basis,subst_conjugation]

theorem shift_inverse (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg (shiftMatrix h (monus h i)) h h) (shiftMatrix h i) h h h)
      (identityMat h) h h := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hi]
  have e := (add_comm (monus h i) i).eqTrans
    ((eq_add_of_le (le_of_lt hi)).eqSymm.eqTrans (zero_add h).eqSymm)
  have prod := shift_product (monus h i) hi
  ipra_rw [e] at prod using [subst_matEq,subst_shiftMatrix]
  exact matEq_trans (matMul_neg_left _ _ _ _ _)
    (matEq_trans (matNeg_congr_matEq (matEq_trans prod (shift_wrap zero hh)))
      (matEq_trans (matNeg_neg _ _ _) (shift_zero h)))

theorem shift_adjoint (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (shiftMatrix h i) h h) (phaseMetric h) h h h)
      (matMul (phaseMetric h) (matNeg (shiftMatrix h (monus h i)) h h) h h h) h h := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hi]
  have fwd := matEq_trans (regRep_stdCol (basis h) h i hi) (matEq_of_eq (basis_at hi))
  have back := regRep_congr_matEq (E := basis h) (matMul_stdCol (conjugation h) h h i hi)
  exact matEq_trans (matMul_congr_left _ h h h (transpose_congr_matEq (matEq_symm fwd)))
    (matEq_trans (basisTraceGram_adjoint_regRep _ _ _ h (stdCol h i) (star hh))
      (matMul_congr_right _ h h h (matEq_trans back (conjugate_regular hi))))

theorem shift_isometry (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (metricGram (phaseMetric h) (shiftMatrix h i) h h) (phaseMetric h) h h :=
  matEq_trans (matMul_congr_left _ h h h (shift_adjoint hi))
    (matEq_trans (matMul_assoc _ _ _ h h h h)
      (matEq_trans (matMul_congr_right _ h h h (shift_inverse hi)) (matMul_id_right _ h h)))

#print axioms shift_inverse
#print axioms shift_adjoint
#print axioms shift_isometry

end LeanProofs.IPRA.Analysis.RationalNegacyclic
