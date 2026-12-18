import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramIdentityBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-! A bounded approximate right inverse gives a positive
determinant floor. The tolerance on the product depends only
on matrix dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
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
open GaussianBoundedInverseApartness (lower_near_one factor_lower)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def tolerance (m : PTm n) := succ (two*sensitivity m two)

private theorem close_bounds (A m D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] entryDistances A (identityTable m) m one D) :
    Γ ⊢[PRAAx] entryBounds A m two := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [e,hd] using [subst_identityTable,subst_cell,subst_entryDistances]
  have d := entry_distance_at _ _ _ _ _ _ _ e hi hj
  have h := entry_bound_at _ _ _ _ _ (identity_bounds _ _ (le_refl _)) hi hj
  have norm := norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hd d) h
  exact bound_congr (.eqRefl _) (succ_eq_add_one one).eqSymm (.eqRefl _) norm

theorem det_near_one (A m : PTm n)
    (e : Γ ⊢[PRAAx] entryDistances A (identityTable m) m one (tolerance m)) :
    Γ ⊢[PRAAx] distanceBounded (scalarDet A m) qone one two := by
  have hd : Γ ⊢[PRAAx] le one (tolerance m) := Common.one_le_succ _
  have d := determinant_distance _ _ _ two _ _ hd (close_bounds _ _ _ hd e)
    (identity_bounds _ _ Common.one_le_two) e
  refine distance_congr (.eqRefl _) (identity_det _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hd Common.one_le_two ?_ d)
  exact le_congr (by ipra_ring) (one_mul _).eqSymm (le_succ_self (two*sensitivity m two))

def rightInverseTest (A X m H : PTm n) :=
  le one H ⋏ entryBounds X m H ⋏
  entryDistances (matrixProduct A X m) (identityTable m) m one (tolerance m)

theorem inverse_floor (A X m H : PTm n) (h : Γ ⊢[PRAAx] rightInverseTest A X m H) :
    Γ ⊢[PRAAx] lower (scalarDet A m) one (two*detCap m H) := by
  unfold rightInverseTest at h
  ipra_rcases h as ⟨hh,hx,near⟩
  have d := det_near_one _ _ near
  have prod := distance_congr (scalar_det_multiply _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) d
  have u : Γ ⊢[PRAAx] le one (detCap m H) := le_add_left _ _
  exact factor_lower _ _ _ _ _ Common.one_le_two u (lower_near_one _ prod)
    (det_bound _ _ _ hh hx)

#print axioms det_near_one
#print axioms inverse_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (tolerance det_near_one rightInverseTest inverse_floor)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
