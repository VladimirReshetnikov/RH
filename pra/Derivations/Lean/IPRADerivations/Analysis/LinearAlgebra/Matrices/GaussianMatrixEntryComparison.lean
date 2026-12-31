import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryVariation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtLoewner
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerPerturbation

/-! # One-sided Gaussian matrix bounds from approximate entries

Replace a reference matrix by a nearby matrix in a quadratic form
comparison. The denominator of the entry error stays unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 16700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianEuclideanDistanceName (fraction)
open RationalArithmetic (add)
open RationalDivision (rationalEq_refl)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (symmetric_matKron matKron_id)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalLoewnerPrecision (perturb)
open RationalMatrixAlgebra (identityMat matMul_congr_left matMul_id_left matEq_trans)
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (loewnerLe_of_hsNormSq)
open RationalPositiveDefiniteEquivalence (loewnerLe positivePivots_matKron)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m P Q R : PTm n}

theorem difference_order (hq : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] entryDistances A B m P Q) :
    let k := m*two
    Γ ⊢[PRAAx] loewnerLe (matSub (realified A m m) (realified B m m) k k)
      (scaleMat (fraction (errorNumerator m P) Q) (identityMat k) k k) k := by
  have he := loewnerLe_of_hsNormSq (symmetric_matKron _ _ _ _ (sym m) (sym two))
    (positivePivots_matKron _ _ _ _ (sym m) (pivots m) (sym two) (pivots two))
    (Common.one_le_succ (two*m*P)) hq (hs_error hq h)
  have hi := matKron_id (Γ := Γ) m two
  exact loewnerLe_congr_matEq
    (matEq_trans (matMul_congr_left _ _ _ _ hi) (matMul_id_left _ _ _))
    (scaleMat_congr_matEq (rationalEq_refl _) hi) he

theorem order_of_entry_distances (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] entryDistances A B m P Q)
    (bound : Γ ⊢[PRAAx] loewnerLe (realified B m m)
      (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two)) :
    let k := m*two
    Γ ⊢[PRAAx] loewnerLe (realified A m m)
      (scaleMat (add R (fraction (errorNumerator m P) Q)) (identityMat k) k k) k :=
  perturb bound (difference_order hq h)

#print axioms difference_order
#print axioms order_of_entry_distances

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
