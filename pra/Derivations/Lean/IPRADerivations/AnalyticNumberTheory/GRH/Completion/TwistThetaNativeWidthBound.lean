import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeGridBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthRefinedScores

/-! At any unmarked detector width, both native refined theta series
for the same retained primitive character satisfy its paid score bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeWidthBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData selected_phase_terms)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaDetectorPanelSchedule (existing_mesh_paid pi_radius_upper)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaNativeGridBound (native_refined_grid_upper)
open TwistThetaPhasePrecision (phasePrecision)
open TwistThetaPrimitiveCatalogueEntries (retainedChartAtTime pairedScore scoreAt retained_entry_at_time)
open TwistThetaPrimitiveCatalogueWidth (selectorData selector unmarked_primitive_entry)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaSelectedRefinedScores (pairedLongerRefinementAtTime score_at_time sum_score_with_common_allowance)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual later native observations at an unmarked candidate,
including the Möbius partner of that same primitive character. -/
def nativeWidthRefinement (i o q k W c s L R p z H : PTm n) : PTm n :=
  pairedLongerRefinementAtTime rawCharacterBody rawMobiusCharacterBody i (pw (q*W) k) L R
    (thetaParity q o) p (nativeData q o c s) z H

/-- Both native refined integrals cost at most the original unmarked
threshold plus `1/32` for all coefficient lengths and refinements. -/
theorem unmarked_native_retained_refinement_le (i o q a k W c s p₀ p z L R H S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (shorter : Γ ⊢[PRAAx] le (pw (q*W) k) S) (phase : Γ ⊢[PRAAx] le (phasePrecision S) s)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (nativeWidthRefinement i o q k W c s L R p z H)
      (add (fraction ((q*W)*(q*W)) two) (fraction one (num 32))) := by
  let T := pw (q*W) k
  let N := coefficientCutoff T
  let K := meshFactor T N
  let j := thetaParity q o
  let x := nativeData q o c s
  let y := data q o s
  let d := retainedChartAtTime q T o s p₀ z
  let ε : PTm n := fraction one (num 64)
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hK := mesh_factor_positive T N hT
  have hπ : Γ ⊢[PRAAx] le (num 8*piBound z) T := le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 8) (pi_radius_upper z))) large
  have mesh := existing_mesh_paid N T z hT hπ
  have hj := theta_parity_le_one q o (Γ := Γ)
  ipra_rcases (selected_amplitudes q o s (N+L) (Common.pos_of_one_le hq) ho) as ⟨coef₁, coef₂⟩
  ipra_rcases (selected_phase_terms q o c s (N+L) (Common.pos_of_one_le hq) ho late) as ⟨phase₁, phase₂⟩
  have left := native_refined_grid_upper rawCharacterBody characterBody L K T S i R j p p₀ x y z s H
    hK hT hR hH mesh hj clock clock₀ coef₁ phase₁ shorter phase
  have right := native_refined_grid_upper rawMobiusCharacterBody mobiusCharacterBody L K T S i R j p p₀ x y z s H
    hK hT hR hH mesh hj clock clock₀ coef₂ phase₂ shorter phase
  have l := rationalLE_congr (.eqRefl _) (add_congr (score_at_time characterBody i T j p₀ y z).eqSymm (.eqRefl ε)) left
  have r := rationalLE_congr (.eqRefl _) (add_congr (score_at_time mobiusCharacterBody i T j p₀ y z).eqSymm (.eqRefl ε)) right
  have combined := rationalLE_congr (.eqRefl _) (sum_score_with_common_allowance
    (scoreAt characterBody i d) (scoreAt mobiusCharacterBody i d) ε) (add_monotone _ _ _ _ l r)
  have error : Γ ⊢[PRAAx] add ε ε ≐ fraction one (num 32) :=
    (add_fraction_same one one (num 64) (by ipra_pos)).eqTrans
      ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
        (fraction_rescale one (num 32) two (by ipra_pos) (by ipra_pos)))
  have score := unmarked_primitive_entry i o q a k W s p₀ z hq hW (lt_of_lt_of_le ho (le_succ_self (count q))) off
  have literal := rationalLE_congr (retained_entry_at_time i o q T s p₀ z ho) (.eqRefl _) score
  exact transitive (rationalLE_congr (.eqRefl _) (add_congr (.eqRefl _) error) combined)
    (add_monotone _ _ _ _ literal (reflexive _))

#print axioms unmarked_native_retained_refinement_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeWidthBound
