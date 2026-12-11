import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSelectedRefinedScores
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthAnnulus

/-! Uniform finite integration for an unmarked candidate of the actual
primitive catalogue detector at a supplied width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthRefinedScores

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open Riemann.ZeroTest (selectAt selectAt_of_eq_zero selectAt_of_eq_succ)
open GeneratedExponentTables (count)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaDetectorPanelSchedule (existing_mesh_paid pi_radius_upper)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaPanelIntegralBound (panelPrecision)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueEntries (retained_entry_at_time principal_entry_at_time)
open TwistThetaPrimitiveCatalogueWidth (selectorData selector unmarked_primitive_entry)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaSelectedRefinedScores (pairedLongerRefinementAtTime paired_longer_refinement_le_at_time)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaWidthAnnulus (widthAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widthPrecision (q k W : PTm n) : PTm n :=
  let T := pw (q*W) k
  panelPrecision (coefficientCutoff T) T

ipra_subst widthPrecision [panelPrecision, precision, coefficientCutoff, rootScale]

/-- One clock at the final width can be used for every earlier shell. -/
theorem width_precision_monotone (q k W V : PTm n) (below : Γ ⊢[PRAAx] le W V) :
    Γ ⊢[PRAAx] le (widthPrecision q k W) (widthPrecision q k V) := by
  have times := pw_le_pw k (mul_le_mul_left q below)
  have cut := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left (num 16384) times) times) times
  unfold widthPrecision panelPrecision precision coefficientCutoff rootScale
  exact Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left (num 64) cut) cut)
    (mul_le_mul_left (num 4) (mul_le_mul_left (num 4096) times))

/-- A width of at least eight supplies enough time range for the existing
numerical mesh, even at the smallest permitted exponent. -/
theorem width_time_large (q k W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le two k) (hW : Γ ⊢[PRAAx] le (num 8) W) :
    Γ ⊢[PRAAx] le (num 48) (pw (q*W) k) := by
  have base : Γ ⊢[PRAAx] le (num 8) (q*W) := le_trans hW
    (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W hq))
  have positive : Γ ⊢[PRAAx] le one (q*W) := le_trans (by ipra_le!) base
  have power : Γ ⊢[PRAAx] le (num 64) (pw (q*W) two) :=
    le_congr (pw_numeral 8 2) (.eqRefl _) (pw_le_pw two base)
  have reserve : Γ ⊢[PRAAx] le (num 48 : PTm n) (num 64) := by ipra_le!
  exact le_trans reserve (le_trans power (pw_le_pw_exp positive hk))

/-- The final shell clock also pays the detector at every preceding
upper shell width. -/
theorem width_precision_at_shell (q k W j H : PTm n) (before : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] le (widthPrecision q k (widthAt W (succ j))) (widthPrecision q k (widthAt W H)) :=
  width_precision_monotone q k _ _ (mul_le_mul_left W (pw_le_pw_exp Common.one_le_two before))

theorem shell_time_large (q k W j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le two k) (hW : Γ ⊢[PRAAx] le (num 4) W) :
    Γ ⊢[PRAAx] le (num 48) (pw (q*widthAt W (succ j)) k) := by
  have step : Γ ⊢[PRAAx] le two (pw two (succ j)) :=
    le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (zero_lt_succ j))
  exact width_time_large q k _ hq hk (le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hW step))

/-- Both finite refined integrals for a catalogue ordinal at that width. -/
def widthCatalogueRefinement (i o q k W s L R p z H : PTm n) : PTm n :=
  let T := pw (q*W) k
  selectAt (eqb o (count q))
    (pairedLongerRefinementAtTime characterBody mobiusCharacterBody i T L R (thetaParity q o) p (data q o s) z H)
    (pairedLongerRefinementAtTime plainBody mobiusBody i T L R one p zero z H)

/-- Every literal unmarked score at this width pays both original finite
integrals uniformly in the fine rooted norm, tail cutoff, and refinement. -/
theorem unmarked_longer_catalogue_refinement_le (i o q a k W s p₀ p z L R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k)) (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (widthCatalogueRefinement i o q k W s L R p z H)
      (add (fraction ((q*W)*(q*W)) two) (fraction one (num 64))) := by
  let T := pw (q*W) k
  let N := coefficientCutoff T
  let fixed := widthCatalogueRefinement i o q k W s L R p z H
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hπ : Γ ⊢[PRAAx] le (num 8*piBound z) T := le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 8) (pi_radius_upper z))) large
  have mesh := existing_mesh_paid N T z hT hπ
  have score := unmarked_primitive_entry i o q a k W s p₀ z hq hW ho off
  ipra_cases (lt_or_eq_of_le (Order.le_of_lt_succ ho)) as [retained, principal]
    with [hq, hR, hH, hT, mesh, clock, clock₀, score]
  · ipra_rcases (selected_amplitudes q o s (N+L) (Common.pos_of_one_le hq) retained) as ⟨first, second⟩
    let j := thetaParity q o
    let x := data q o s
    have read : _ ⊢[PRAAx] fixed ≐
        pairedLongerRefinementAtTime characterBody mobiusCharacterBody i T L R j p x z H :=
      selectAt_of_eq_zero _ _ (eqb_of_ne (Common.ne_of_lt retained))
    have bound := paired_longer_refinement_le_at_time characterBody mobiusCharacterBody i T L R j p p₀ x z H
      hT hR hH (theta_parity_le_one q o) mesh clock clock₀ first second
    have entry := rationalLE_congr (retained_entry_at_time i o q T s p₀ z retained) (.eqRefl _) score
    exact transitive (rationalLE_congr read.eqSymm (.eqRefl _) bound) (add_monotone _ _ _ _ entry (reflexive _))
  · have read : _ ⊢[PRAAx] fixed ≐ pairedLongerRefinementAtTime plainBody mobiusBody i T L R one p zero z H :=
      selectAt_of_eq_succ _ _ (eqb_of_eq principal)
    have bound := paired_longer_refinement_le_at_time plainBody mobiusBody i T L R one p p₀ zero z H
      hT hR hH (le_refl one) mesh clock clock₀ (plain_unit_amplitudes (N+L) zero) (mobius_unit_amplitudes (N+L) zero)
    have entry := rationalLE_congr (principal_entry_at_time i o q T s p₀ z principal) (.eqRefl _) score
    exact transitive (rationalLE_congr read.eqSymm (.eqRefl _) bound) (add_monotone _ _ _ _ entry (reflexive _))

#print axioms width_precision_monotone
#print axioms width_time_large
#print axioms width_precision_at_shell
#print axioms shell_time_large
#print axioms unmarked_longer_catalogue_refinement_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthRefinedScores
