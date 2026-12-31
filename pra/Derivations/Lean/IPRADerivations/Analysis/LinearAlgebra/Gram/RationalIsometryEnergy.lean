import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds
import IPRADerivations.Foundations.SequenceBounds

/-! # Column energies of a scaled rational isometry

The j-th column of a scaled isometry has energy D² times the j-th
diagonal entry of the metric. For positive semidefinite metrics the
trace therefore bounds all these energies at once. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply_monotone)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLocalInversion (scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_trans matEq_at)
open RationalMatrixTraceAndProjectors (matTrace metricGram)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalOrthogonalBasis (colVec metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteEquivalence (posSemiDef posSemiDef_of_positivePivots)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSignedInteger (natCode natCode_multiply natCode_nonnegative natCode_order)
open RationalSpectralAndTraceBounds (diag_le_trace_of_posSemiDef)
open RationalSymmetricFactorization (symmetric positivePivots)
open private self_le_square from IPRADerivations.Foundations.SequenceBounds

variable {n : ℕ} {Γ : List (Fm PTm n)} {H γ m w j : PTm n}

theorem isometry_energy_le (D : PTm n)
    (psd : Γ ⊢[PRAAx] posSemiDef H m) (tr : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram H γ m m) H m m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (colVec (scaleMat (natCode D) γ m m) m j) m)
      (natCode (D*D*w)) := by
  have gram := matEq_trans (metricGram_scale_basis H (natCode D) γ m m)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply D D)) iso)
  have diag := rationalEq_trans (matEq_at gram hj hj)
    (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hj hj))
  have upper := rationalLE_congr (.eqRefl _) tr (diag_le_trace_of_posSemiDef psd hj)
  refine rationalLE_of_rationalEq_left (rationalEq_trans (rationalEq_symm diag)
    (metricGram_diag_eq_quadForm _ _ _ _ _ hj)) ?_
  exact rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative _) upper)

theorem isometry_energy (D : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric H m) (piv : Γ ⊢[PRAAx] positivePivots H m)
    (tr : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram H γ m m) H m m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (colVec (scaleMat (natCode D) γ m m) m j) m)
      (natCode ((D*w)*(D*w))) := by
  refine transitive (isometry_energy_le D (posSemiDef_of_positivePivots _ _ sym piv) tr iso hj)
    (natCode_order _ _ ?_)
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (D*D) (self_le_square w))

#print axioms isometry_energy_le
#print axioms isometry_energy

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
