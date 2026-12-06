import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianCompletedVandermondeProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianApproximateDeterminantConjugation
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalSeparatedDeflation

/-! # A uniform inverse bound from pairwise root separation

A lower bound for all original pair differences bounds the reciprocal
of the actual Vandermonde determinant. The two products retain the
order of the selected root list.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianVandermondeSeparationReciprocal

open_ipra
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianCompletedVandermondeProduct (determinant_product)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalFiniteLowerProduct (factorsLower subst_factorsLower uniform_product_lower)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRationalSeparatedDeflation (separation subst_separation)
open GaussianRationalLowerBounds
  (lower lower_congr lower_from_representation lower_to_cleared norm_positive inverse_bound)
open GaussianScalarDeterminant (scalarDet)
open GaussianVandermondeNewtonPolynomials
  (differenceBody differenceData differenceProduct pairBody pairProduct subst_differenceData difference_body_at pair_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length

private theorem difference_factors (L B j : PTm n) (h : Γ ⊢[PRAAx] separation L B)
    (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] factorsLower differenceBody j (differenceData L (entry L j)) B := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh j) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] separation (sh L) (sh B) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_separation] using h.shift.wk
  have hjs : Δ ⊢[PRAAx] lt (sh j) (length (sh L)) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_lt, Foundations.SequenceComposition.subst_length] using hj.shift.wk
  have oneRow := GaussianRationalSeparatedDeflation.separated_at (sh L) (sh B) (var 0) (sh j) hs hjs Prf.hyp0
  simpa only [Δ, sh, Syn.shift, subst_differenceData, Foundations.MasterCertificate.subst_entry] using
    lower_congr (difference_body_at (sh L) (entry (sh L) (sh j)) (var 0)).eqSymm (.eqRefl _) (.eqRefl _) oneRow

private theorem lower_mono_den (q B D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le B D) (h : Γ ⊢[PRAAx] lower q one B) : Γ ⊢[PRAAx] lower q one D := by
  have raw := lower_to_cleared q (rawGaussian q) (rawDen q) one B (raw_den_positive q) hB (raw_represents q) h
  exact lower_from_representation q (rawGaussian q) (rawDen q) one D (raw_den_positive q) (le_trans hB hD)
    (raw_represents q) (le_trans raw (mul_le_mul_right _ (le_mul_mono hD hD)))

/-- The original completed Vandermonde determinant has a reciprocal
bound independent of the precision that produced the list. -/
theorem reciprocal_of_separated_roots (L m B : PTm n)
    (hL : Γ ⊢[PRAAx] length L ≐ m)
    (hB : Γ ⊢[PRAAx] le one B) (sep : Γ ⊢[PRAAx] separation L B) :
    Γ ⊢[PRAAx] reciprocalBound (W L m) m (pw (pw B m) m) := by
  let H := pw B m
  let D := pw H m
  have factors : Γ ⊢[PRAAx] factorsLower pairBody m L H := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh m) :: Γ.map Fm.shift
    have ss : Δ ⊢[PRAAx] separation (sh L) (sh B) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_separation] using sep.shift.wk
    have hLs : Δ ⊢[PRAAx] length (sh L) ≐ sh m := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, Fm.subst_eq, Foundations.SequenceComposition.subst_length] using hL.shift.wk
    have b : Δ ⊢[PRAAx] le one (sh B) := (Order.shift_one_le hB).wk
    have hi : Δ ⊢[PRAAx] lt i (sh m) := Prf.hyp0
    have former : Δ ⊢[PRAAx] lower (differenceProduct (sh L) (entry (sh L) i) i) one (pw (sh B) i) :=
      uniform_product_lower differenceBody i (differenceData (sh L) (entry (sh L) i)) (sh B) b
        (difference_factors (sh L) (sh B) i ss (lt_congr (.eqRefl _) hLs.eqSymm hi))
    have grow := GaussianFactorBudget.power_monotone_length (sh B) i (sh m) b (le_of_lt hi)
    simpa only [Δ, i, H, sh, Syn.shift, subst_ap2, pair_body_at] using
      lower_mono_den (differenceProduct (sh L) (entry (sh L) i) i) (pw (sh B) i) (pw (sh B) (sh m))
        (pw_one_le b i) grow former
  have product : Γ ⊢[PRAAx] lower (pairProduct L m) one D :=
    uniform_product_lower pairBody m L H (pw_one_le hB m) factors
  have det := (determinant_product L m (le_congr hL.eqSymm (.eqRefl _) (le_refl _))).eqTrans
    (by ipra_congr (pairProduct (var 0) (var 1) : PTm 2) with [.eqRefl L, hL])
  have detLower : Γ ⊢[PRAAx] lower (scalarDet (W L m) m) one D :=
    lower_congr det.eqSymm (.eqRefl _) (.eqRefl _) product
  have den := pw_one_le (pw_one_le hB m) m
  exact .andI (norm_positive _ _ _ (le_refl one) den detLower) (inverse_bound _ _ _ (le_refl one) den detLower)

end LeanProofs.IPRA.Analysis.GaussianVandermondeSeparationReciprocal
