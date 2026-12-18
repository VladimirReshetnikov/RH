import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalInverseFamily
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalOrthogonalWeights
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Computed inverses of orthogonal families

For a square isometry the left inverse computed by the column
solver preserves the metrics in the reverse direction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalFullRankSolver (fullColumns full_of_left_inverse leftInverse subst_leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLiftChainExchange (metricGram_id_basis metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricPairing (pairing_isometry)
open GaussianRationalRowIndependence (transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H V m N : PTm n}

theorem RationalFullRankSolver.left_inverse_isometry
    (rank : Γ ⊢[PRAAx] fullColumns V m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G V m m) H m m) :
    Γ ⊢[PRAAx] matEq (metricGram H (leftInverse V m m) m m) G m m := by
  let L := leftInverse V m m
  have right := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ rank)
  exact matEq_trans (pairing_isometry G H V L L m m m iso)
    (matEq_trans (metricGram_congr_matEq (matEq_refl G m m) right) (metricGram_id_basis G m))

theorem RationalFullRankSolver.left_inverse_orthogonal
    (iso : Γ ⊢[PRAAx] matEq (metricGram (identityMat m) V m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat m) (leftInverse V m m) m m) (identityMat m) m m :=
  left_inverse_isometry (full_of_left_inverse (R := matMul (transpose V m m) (identityMat m) m m m) iso) iso

theorem RationalFullRankSolver.orthogonal_inverse_matrix {A : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul (transpose A m m) A m m m) (identityMat m) m m) :
    let X := leftInverse A m m
    Γ ⊢[PRAAx] matEq (matMul (transpose X m m) X m m m) (identityMat m) m m := by
  intro X
  have e := left_inverse_orthogonal (V := A)
    (matEq_trans (matMul_congr_left A m m m (matMul_id_right _ _ _)) h)
  exact matEq_trans (matMul_congr_left X m m m (matEq_symm (matMul_id_right _ _ _))) e

namespace RationalDeterminantFamily

theorem inverse_orthogonal (h : Γ ⊢[PRAAx] orthogonal V m N) :
    Γ ⊢[PRAAx] orthogonal (inverse V m N) m N := by
  unfold orthogonal
  ipra_enter [hi] with [h] using [subst_orthogonal,subst_inverse,subst_metricGram,subst_identityMat,
    subst_entry,subst_matEq]
  ipra_scope i sh Δ shifting [V,m]
  ipra_rw [inverse_at V' m' hi] using [subst_matEq,subst_metricGram]
  exact RationalFullRankSolver.left_inverse_orthogonal (orthogonal_at h hi)

theorem orthogonal_units (m N : PTm n) : Γ ⊢[PRAAx] orthogonal (units m N) m N := by
  unfold orthogonal
  ipra_enter [hi] using [subst_units,subst_metricGram,subst_identityMat,subst_entry,subst_matEq]
  ipra_rw [units_at _ hi] using [subst_matEq,subst_metricGram]
  exact metricGram_id_basis _ _

#print axioms RationalFullRankSolver.left_inverse_isometry
#print axioms RationalFullRankSolver.left_inverse_orthogonal
#print axioms RationalFullRankSolver.orthogonal_inverse_matrix
#print axioms inverse_orthogonal
#print axioms orthogonal_units

end RationalDeterminantFamily

end LeanProofs.IPRA.Analysis
