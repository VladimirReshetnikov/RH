import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrincipalMixedPerronColumns

/-! Retiming the principal scalar window on the original physical Perron grid. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment subst_segment)
open PrincipalRightLiteralPrefix (clock_le_anchor_floor)
open PrincipalRightRealWeightDifference (weightFloor)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedPrimePowerEulerName (clock subst_clock)
open RetainedPrincipalMixedPerronColumns (phase scalar_row_at scalarBody scalarData scalarWindow subst_scalarData)
open RetainedRightContourRootSum (rowWeight weightRows subst_weightRows)
open RetainedRightContourValueTransfer
  (weightNumerator weightDenominator weight_denominator_positive weight_bound subst_weightNumerator subst_weightDenominator)
open RetainedRightPerronSeparation (scalarCell scalarPerronWindow scalar_perron_row_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two precision changes on the same actual principal phase cost four units of the retained clock. -/
theorem mixed_phase_against_retained (s S H T X p j N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le (clock s) p) :
    Γ ⊢[PRAAx] distanceBounded (phase S H T X p j N)
      (weightedPhase (clock s) (clock s) two one j (S*H) S N) (num 4) (unit (clock s)) := by
  let c := clock s
  let floorClock := weightFloor p one T
  let K := cutoffClock X floorClock p j (S*H) S
  have hK := le_trans hp (le_trans (clock_le_anchor_floor p T) (clock_accepts_floor X floorClock p j (S*H) S))
  have difference := RawCharacterPrecision.weighted_phase_later K c p two one j (S*H) S N hN hp
  have weights := RawCharacterWeightPrecision.weighted_phase_later c K c two one j (S*H) S N
    (le_refl one) hK (.andI hN hS)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ one (num 3) (unit c) (unit_positive c) difference weights)

/-- The actual mixed bare scalar column compares with the character-independent retained Perron
column at the same kernel clock, physical grid, height and coefficient index. -/
theorem mixed_scalar_against_retained (K s y h q S H U T X p N : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (clock s) p) :
    Γ ⊢[PRAAx] distanceBounded (scalarWindow K y h q S H U T X p N)
      (scalarPerronWindow K s y h S H U N)
      ((two*U)*(weightNumerator y h*num 4)) (weightDenominator h S*unit (clock s)) := by
  let a := monus (S*H) U
  let M := two*U
  let W := segment (weightRows K y h S H) a M
  let A := scalarData K y h q S H U T X p N
  let B := pairT N (RetainedRightPerronSeparation.data s zero zero S H a W)
  let C := weightNumerator y h
  let D := weightDenominator h S
  have hD := weight_denominator_positive h S hh hS
  change Γ ⊢[PRAAx] distanceBounded (sum scalarBody M A) (sum RetainedRightPerronSeparation.scalarBody M B)
    (M*(C*num 4)) (D*unit (clock s))
  refine sum_distance scalarBody RetainedRightPerronSeparation.scalarBody M A B (C*num 4) (D*unit (clock s))
    (positive_product _ _ hD (unit_positive (clock s))) (.allI (.impI ?_))
  let t (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*t U) :: Γ.map Fm.shift
  let a' := monus (t S*t H) (t U)
  let j := a'+i
  have hi : Δ ⊢[PRAAx] lt i (two*t U) := Prf.hyp0
  have hu : Δ ⊢[PRAAx] le (t U) (t S*t H) := by
    simpa only [t,Δ,Syn.shift,PTm.subst_mul] using (Order.shift_le hU).wk
  have hs := (Order.shift_one_le hS).wk (ψ := lt i (two*t U))
  have hn := (Order.shift_one_le hN).wk (ψ := lt i (two*t U))
  have hp' : Δ ⊢[PRAAx] le (clock (t s)) (t p) := by
    simpa only [t,Δ,Syn.shift,subst_clock] using (Order.shift_le hp).wk
  have he := mixed_phase_against_retained (t s) (t S) (t H) (t T) (t X) (t p) j (t N) hs hn hp'
  have wt := weight_bound (Γ := Δ) (t K) (t y) (t h) (t S) (t H) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk hs
  have dp := weight_denominator_positive (t h) (t S) (Order.shift_one_le hh).wk hs
  have hx := distance_mul_left dp (unit_positive (clock (t s))) wt he
  have ra := scalar_row_at (t K) (t y) (t h) (t q) (t S) (t H) (t U) (t T) (t X) (t p) (t N) i hu hi
  have rb := scalar_perron_row_at (t K) (t s) (t y) (t h) (t S) (t H) (t U) (t N) i hu hi
  simp only [A,B,C,D,a,M,W,Syn.shift,subst_scalarData,subst_pairT,RetainedRightPerronSeparation.subst_data,
    subst_segment,subst_weightRows,subst_weightNumerator,subst_weightDenominator,subst_unit,subst_clock,
    PTm.subst_monus,PTm.subst_mul,PTm.subst_num,two,PTm.subst_succ,PTm.subst_zero]
  exact distance_congr ra.eqSymm rb.eqSymm (.eqRefl _) (.eqRefl _) hx

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronRetiming
