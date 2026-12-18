import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceApart
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramApproximateInverse
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-! Stabilize a nonzero square determinant. The comparison precision and denominator depend only on the proposed rational matrix X, before reading the later matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_under_half_error)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances entry_distance_at subst_entryDistances)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiniteRoots (norm_positive_of_nonzero_representation)
open GaussianRationalHorner (qzero)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianScalarDeterminantVariation (determinant_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorDen (X m : PTm n) := rawDen (scalarDet X m)

def minorPrecision (X m : PTm n) :=
  succ ((two*minorDen X m)*sensitivity m (one + cap X m m))

theorem denominator_floor (X m : PTm n) (h : Γ ⊢[PRAAx] neg (scalarDet X m ≐ qzero)) :
    Γ ⊢[PRAAx] lower (scalarDet X m) one (minorDen X m) := by
  let d := scalarDet X m
  have hd := raw_den_positive (Γ := Γ) d
  have rep := raw_represents (Γ := Γ) d
  have pos := norm_positive_of_nonzero_representation d (rawGaussian d) (rawDen d)
    (scalar_det_canonical _ _) hd rep h
  apply lower_from_representation _ _ _ _ _ hd hd rep
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (rawDen d*rawDen d) pos)

private theorem nearby (A X m R : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] entryDistances A X m one R) :
    Γ ⊢[PRAAx] entryBounds A m (one + cap X m m) ⋏ entryBounds X m (one + cap X m m) := by
  refine .andI ?_ ?_
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] with [hr,h] using [subst_entryDistances,subst_cell,subst_cap]
    ipra_scope [i,j] sh Δ shifting [X,m]
    exact norm_from_distance_same (le_refl one)
      (distance_radius_mono_den (le_refl one) hr (entry_distance_at _ _ _ _ _ _ _ h hi hj))
      (cap_at X' m' m' i j hi hj)
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] using [subst_cell,subst_cap]
    ipra_scope [i,j] sh Δ shifting [X,m]
    exact bounded_radius_mono_one (le_add_left _ _) (cap_at X' m' m' i j hi hj)

theorem stable_minor (A X m : PTm n) (h : Γ ⊢[PRAAx] neg (scalarDet X m ≐ qzero))
    (e : Γ ⊢[PRAAx] entryDistances A X m one (minorPrecision X m)) :
    Γ ⊢[PRAAx] lower (scalarDet A m) one (two*minorDen X m) := by
  have hr : Γ ⊢[PRAAx] le one (minorPrecision X m) := Common.one_le_succ _
  have pair := nearby A X m _ hr e
  have dist := determinant_distance _ _ _ _ _ _ hr pair.andE₁ pair.andE₂ e
  exact lower_under_half_error _ _ _ _ _ _ (raw_den_positive _) hr (denominator_floor X m h) dist
    (le_congr (by ipra_ring) (one_mul _).eqSymm (le_succ_self ((two*minorDen X m)*sensitivity m (one+cap X m m))))

#print axioms denominator_floor
#print axioms stable_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (minorDen minorPrecision denominator_floor stable_minor)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
