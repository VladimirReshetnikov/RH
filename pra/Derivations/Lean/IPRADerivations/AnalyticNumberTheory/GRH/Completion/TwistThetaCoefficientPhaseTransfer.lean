import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterTablePrecision

/-! Compare the detector's fixed shrunken coefficient observations with
later native observations of the same retained primitive packet. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCoefficientPhaseTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample table_sample_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance term_distance_at)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GeneratedExponentTables (count block subst_count)
open NonprincipalExponentCoefficient (valueTable)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedCharacterTablePrecision (retained_table_distance)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody
  characterValue characterData subst_characterData character_distance character_at raw_character_at mobius_character_at
  raw_mobius_character_at)
open TwistThetaOrdinaryAmplitudes (mobiusValue mobius_bounded)
open TwistThetaRetainedPrimitiveData (data)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst phaseClock [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
ipra_subst data

def rowError : PTm n := productBudget+one

ipra_subst rowError [productBudget]

def nativeData (Q o c s : PTm n) : PTm n := characterData (conductor Q o) (primitiveOrdinal Q o) c s

ipra_subst nativeData

/-- The two native clocks sample the same packet even when the argument
is outside the least residue interval. -/
theorem native_clock_transfer (q o c d N u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (early : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c) (late : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] distanceBounded (sample q o d N) (sample q o c N) productBudget (unit u) := by
  let T := entry (block q) o
  let l := valueTable (sndT T) q (fstT T) d
  let r := valueTable (sndT T) q (fstT T) c
  let i := rem N q
  have dist := term_distance_at rowBody rowBody q l r productBudget (unit u) i
    (retained_table_distance q o c d u hq ho early late) (rem_lt' hq N)
  have readL : Γ ⊢[PRAAx] inst2 rowBody i l ≐ sample q o d N := by
    simpa only [row_body_at] using table_sample_at q o d N hq
  have readR : Γ ⊢[PRAAx] inst2 rowBody i r ≐ sample q o c N := by
    simpa only [row_body_at] using table_sample_at q o c N hq
  exact distance_congr readL readR (.eqRefl _) (.eqRefl _) dist

private theorem shrunken_to_native (q o c s N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] distanceBounded (sample q o c N) (characterValue q o (phaseClock (succ s)) s N) rowError (unit s) := by
  let p := phaseClock (succ s)
  have early : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p := by
    unfold p phaseClock phasePrecisionFloor
    ipra_le!
  have native := native_clock_transfer q o p c N s hq ho early late
  have shrink := character_distance q o p s N hq ho (le_refl p)
  have back := distance_symmetric _ _ _ _ (unit_positive s) shrink
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s) native back

/-- The original primitive character and its Möbius-weighted row have
one error bound, uniformly at every live coefficient index. -/
theorem selected_phase_terms (Q o c s N : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    let raw := nativeData Q o c s
    let observed := data Q o s
    Γ ⊢[PRAAx] termsDistance rawCharacterBody characterBody N raw observed rowError (unit s) ⋏
      termsDistance rawMobiusCharacterBody mobiusCharacterBody N raw observed rowError (unit s) := by
  intro raw observed
  have selected := selected_induces Q o hQ ho
  unfold induces at selected
  ipra_rcases selected as ⟨good, _, index, _⟩
  have hq := Common.pos_of_one_le good
  refine .andI ?_ ?_
  · unfold termsDistance
    ipra_enter [_hi] with [hq, index, late] using [raw, observed, subst_nativeData, subst_data, subst_rowError,
      subst_phaseClock, GaussianCoefficientNameBounds.subst_unit, subst_count]
    let sh (t : PTm n) := Syn.shift t
    let q := conductor (sh Q) (sh o)
    let b := primitiveOrdinal (sh Q) (sh o)
    exact distance_congr (raw_character_at q b (sh c) (sh s) (var 0)).eqSymm
      (character_at q b (phaseClock (succ (sh s))) (sh s) (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
      (shrunken_to_native q b (sh c) (sh s) (succ (var 0)) hq index late)
  · unfold termsDistance
    ipra_enter [_hi] with [hq, index, late] using [raw, observed, subst_nativeData, subst_data, subst_rowError,
      subst_phaseClock, GaussianCoefficientNameBounds.subst_unit, subst_count]
    let sh (t : PTm n) := Syn.shift t
    let q := conductor (sh Q) (sh o)
    let b := primitiveOrdinal (sh Q) (sh o)
    have near := shrunken_to_native q b (sh c) (sh s) (succ (var 0)) hq index late
    exact distance_congr (raw_mobius_character_at q b (sh c) (sh s) (var 0)).eqSymm
      (mobius_character_at q b (phaseClock (succ (sh s))) (sh s) (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
      (multiply_distance_bound _ _ _ _ _ (unit_positive (sh s)) (mobius_bounded (succ (var 0))) near)

#print axioms native_clock_transfer
#print axioms selected_phase_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCoefficientPhaseTransfer
