import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedGridQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueChoice

/-! The selected prime controls the two original finite refined integrals
simultaneously for each retained primitive character and the principal row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSelectedRefinedScores

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_commutative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open GeneratedExponentTables (count)
open TwistChoiceCount (detectorBound primeBound)
open TwistChoiceSelection (chosen parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaDetectorPanelSchedule (scheduled_detector_mesh_paid)
open TwistThetaDetectorSchedule (timeCutoff timeRoot time_root_positive)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaPanelIntegralBound (panelPrecision)
open TwistThetaPrimitiveCatalogueChoice (supply selected_primitive_entry)
open TwistThetaPrimitiveCatalogueEntries (chart scoreAt pairedScore score_at_chart retained_entry principal_entry)
open TwistThetaPrimitiveCatalogueSelector (selectorData selector)
open TwistThetaRefinedGridQuadrature (refinedGrid original_refined_grid_upper)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pair_allowance (l m : PTm n) :
    let ε := fraction one (num 128)
    Γ ⊢[PRAAx] add (add l ε) (add m ε) ≐ add (add l m) (fraction one (num 64)) := by
  intro ε
  have combine := (add_fraction_same (Γ := Γ) one one (num 128) (by ipra_pos)).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
      (fraction_rescale one (num 64) two (by ipra_pos) (by ipra_pos)))
  exact (add_associative l ε (add m ε)).eqTrans
    ((add_congr (.eqRefl l) ((add_associative ε m ε).eqSymm.eqTrans
      ((add_congr (add_commutative ε m) (.eqRefl ε)).eqTrans (add_associative m ε ε)))).eqTrans
      ((add_associative l m (add ε ε)).eqSymm.eqTrans (add_congr (.eqRefl _) combine)))

def pairedRefinement (f g : PTm 2) (i q k h R j p x z H : PTm n) : PTm n :=
  let T := timeCutoff q k h
  let N := coefficientCutoff T
  let K := meshFactor T N
  add (refinedGrid f N i K T R j p x z H) (refinedGrid g N i K T R j p x z H)

/-- The two refined grid integrals for one character cost at most its
literal paired score and `1/64` in finite panel error. -/
theorem paired_refinement_le (f g : PTm 2) (i q k h R j p x z H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) (hj : Γ ⊢[PRAAx] le j one)
    (clock : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff (timeCutoff q k h)) (timeCutoff q k h)) p)
    (first : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff (timeCutoff q k h)) x)
    (second : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff (timeCutoff q k h)) x) :
    let T := timeCutoff q k h
    let N := coefficientCutoff T
    let p₀ := panelPrecision N T
    Γ ⊢[PRAAx] rationalLE (pairedRefinement f g i q k h R j p x z H)
      (add (pairedScore f g i (chart q k h j p₀ x z)) (fraction one (num 64))) := by
  intro T N p₀
  let K := meshFactor T N
  let a := chart q k h j p₀ x z
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le (time_root_positive q k h hq) k
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hK := mesh_factor_positive T N hT
  have mesh := scheduled_detector_mesh_paid q k h N z hq hk
  have left := original_refined_grid_upper f N K T i R j p p₀ x z H hN hK hT hR hH mesh hj clock (le_refl p₀) first
  have right := original_refined_grid_upper g N K T i R j p p₀ x z H hN hK hT hR hH mesh hj clock (le_refl p₀) second
  have readL := score_at_chart (Γ := Γ) f i q k h j p₀ x z
  have readR := score_at_chart (Γ := Γ) g i q k h j p₀ x z
  have l := rationalLE_congr (.eqRefl _) (add_congr readL.eqSymm (.eqRefl _)) left
  have r := rationalLE_congr (.eqRefl _) (add_congr readR.eqSymm (.eqRefl _)) right
  exact rationalLE_congr (.eqRefl _) (pair_allowance (scoreAt f i a) (scoreAt g i a)) (add_monotone _ _ _ _ l r)

/-- Use the same actual selected prime for both finite integrals of each
retained primitive character, with the original detector threshold. -/
theorem selected_retained_refinement_le (o q a k h s p z pᵣ R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k)
    (primes : Γ ⊢[PRAAx] supply q a k h) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff (timeCutoff q k h)) (timeCutoff q k h)) p) :
    let T := timeCutoff q k h
    let N := coefficientCutoff T
    let p₀ := panelPrecision N T
    let y := parameters q a (selectorData q k h s p₀ z)
    let d := chosen selector (primeBound q k h) y
    Γ ⊢[PRAAx] rationalLE
      (pairedRefinement characterBody mobiusCharacterBody (pred d) q k h R (thetaParity q o) p (data q o s) z H)
      (add (fraction (detectorBound q k h) two) (fraction one (num 64))) := by
  intro T N p₀ y d
  have hk₁ := le_trans Common.one_le_two hk
  ipra_rcases (selected_amplitudes q o s N (Common.pos_of_one_le hq) ho) as ⟨first, second⟩
  have seen := paired_refinement_le characterBody mobiusCharacterBody (pred d) q k h R (thetaParity q o)
    p (data q o s) z H hq hk₁ hR hH (theta_parity_le_one q o) clock first second
  have score := selected_primitive_entry o q a k h s p₀ z pᵣ hq hk primes (lt_of_lt_of_le ho (le_succ_self (count q)))
  have literal := rationalLE_congr (retained_entry (pred d) o q k h s p₀ z ho) (.eqRefl _) score
  exact transitive seen (add_monotone _ _ _ _ literal (reflexive _))

/-- The appended principal row is controlled at the very same selected
prime and with the same finite panel allowance. -/
theorem selected_principal_refinement_le (q a k h s p z pᵣ R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k)
    (primes : Γ ⊢[PRAAx] supply q a k h) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff (timeCutoff q k h)) (timeCutoff q k h)) p) :
    let T := timeCutoff q k h
    let N := coefficientCutoff T
    let p₀ := panelPrecision N T
    let y := parameters q a (selectorData q k h s p₀ z)
    let d := chosen selector (primeBound q k h) y
    Γ ⊢[PRAAx] rationalLE (pairedRefinement plainBody mobiusBody (pred d) q k h R one p zero z H)
      (add (fraction (detectorBound q k h) two) (fraction one (num 64))) := by
  intro T N p₀ y d
  have hk₁ := le_trans Common.one_le_two hk
  have seen := paired_refinement_le plainBody mobiusBody (pred d) q k h R one p zero z H hq hk₁ hR hH (le_refl one)
    clock (plain_unit_amplitudes N zero) (mobius_unit_amplitudes N zero)
  have score := selected_primitive_entry (count q) q a k h s p₀ z pᵣ hq hk primes (le_refl (succ (count q)))
  have literal := rationalLE_congr (principal_entry (pred d) (count q) q k h s p₀ z (.eqRefl _)) (.eqRefl _) score
  exact transitive seen (add_monotone _ _ _ _ literal (reflexive _))

#print axioms selected_retained_refinement_le
#print axioms selected_principal_refinement_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSelectedRefinedScores
