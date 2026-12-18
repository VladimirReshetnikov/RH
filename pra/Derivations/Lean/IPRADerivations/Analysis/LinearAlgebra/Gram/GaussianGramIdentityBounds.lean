import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse

/-! Compare with the identity to bound a determinant directly
from entry bounds, in every dimension including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances rowDistances
  entry_bound_at entry_distance_at subst_entryBounds subst_entryDistances)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  norm_from_distance_same distance_radius_mono_den distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone bound_congr qone_bounded)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantVariation (determinant_distance)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup identity_det)
open private delta_bound from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_bounds (m H : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] entryBounds (identityTable m) m H := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hh] using [subst_identityTable,subst_cell]
  exact bounded_radius_mono_one hh (bound_congr (identity_lookup _ _ _ hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) (delta_bound _ _))

private theorem via_zero (x y H : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x H one) (hy : Γ ⊢[PRAAx] bounded y one one) :
    Γ ⊢[PRAAx] distanceBounded x y (H+one) one :=
  distance_triangle_same _ _ _ _ _ _ (le_refl _)
    ((distance_zero_iff x H one (le_refl _)).iffMpr hx)
    (distance_symmetric _ _ _ _ (le_refl _) ((distance_zero_iff y one one (le_refl _)).iffMpr hy))

def detCap (m H : PTm n) := sensitivity m H*(H+one)+one

theorem det_bound (A m H : PTm n) (hh : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] entryBounds A m H) :
    Γ ⊢[PRAAx] bounded (scalarDet A m) (detCap m H) one := by
  have e : Γ ⊢[PRAAx] entryDistances A (identityTable m) m (H+one) one := by
    unfold entryDistances rowDistances
    ipra_enter [hi,hj] with [ha] using [subst_identityTable,subst_cell,subst_entryBounds]
    exact via_zero _ _ _ (entry_bound_at _ _ _ _ _ ha hi hj)
      (entry_bound_at _ _ _ _ _ (identity_bounds _ _ (le_refl _)) hi hj)
  have near := determinant_distance _ _ _ _ _ _ (le_refl _) ha (identity_bounds m H hh) e
  exact norm_from_distance_same (le_refl _) near
    (bound_congr (identity_det m).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded)

#print axioms identity_bounds
#print axioms det_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (identity_bounds detCap det_bound)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
