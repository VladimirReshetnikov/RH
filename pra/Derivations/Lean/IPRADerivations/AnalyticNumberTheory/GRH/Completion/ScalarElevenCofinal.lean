import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCofinal

/-!
# The cofinal near bound from the scalar inequality with the constant eleven

`TerminalScalarReduction.near_bound_of_scalar` derives the cofinal near bound
`n^t · E^(2t) ≤ D^(2t) · n` from `T ≤ W + 10·U` by building the terminal comparison at rank and
dimension one (`terminal_of_scalar`), and the comparison is then read back, inside
`PrimeRemainderOneSidedTransfer.near_remainder_of_terminal_volumes`, as `T ≤ W + 11·U`
(`main_inequality_from_original_rank`). No step after that reading uses more than `11`. Encoding
`T ≤ W + 11·U` as a terminal comparison is not possible in general: with the volume rows, the reserve
`10·(eu+el) ≤ r·U` and the rank fraction `2N²b·dim ≤ (2N²b+1)·r`, the comparison gives at most
`r·(T−W) ≤ 10·r·U + 9·(dim−r)·U + r·U/10`, which is below `11·r·U` once `2N²b > 10`. So the chain is
restated from the scalar row (`ScalarElevenTransfer`) upward.

Results, for arbitrary terms in an arbitrary context of one free variable:

* `cofinal_near_bound11`, `near_bound_at_weight_base11`: the conclusions of
  `PrimeRemainderCofinalNearScale.cofinal_near_bound` and
  `PrimeRemainderCofinalWeightBase.near_bound_at_weight_base` from `T ≤ W + 11·U`;
* `near_bound_of_scalar11`: **the cofinal near bound `n^t · E^(2t) ≤ D^(2t) · n` at order `t`** from
  the two source guards, the cutoff floor `cutoffWithPlaces s t ≤ n`, `1 ≤ M` and `T ≤ W + 11·U` at
  the computed places, the selected far cutoff, the conductor and the weight base. The conclusion is
  literally that of `near_bound_of_scalar`: same order, same exponent, same constant;
* `scalarAtCutoff11`: `T ≤ W + 11·U` at the cutoff coordinate of a packed input (the 11-version of
  `NearRowsCofinal.scalarAtCutoff`), and `scalar11_of_scalar`: the 10-version implies it;
* `packed_near_bound11`, `moving_power_at11`: the 11-versions of `NearRowsCofinal.packed_near_bound`
  and `NearRowsCofinal.moving_power_at`.

Not proved here: the scalar inequality `T ≤ W + 11·U` (hypothesis `scalar`), the two source guards,
the cutoff floor and `1 ≤ M`; in `moving_power_at11` these are hypotheses in the context `[G]` and the
guard `G` at the packed input is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenCofinal

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent toleranceExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator selected_weight_base)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalScalarReduction (leftAmount lossUnit rightAmount)
open ScalarElevenTransfer (eleven_of_ten paired_near_power_bound11 scalarRow11)
open NearRowsNodes (nearPower near_power_cutoff_congr subst_nearPower)
open NearRowsCofinal (cutoffCoordinate movingNeg movingPos movingPower movingSource scalarAtCutoff)

variable {Γ : List (Fm PTm 1)}

/-- **`cofinal_near_bound` from `T ≤ W + 11·U`.** -/
theorem cofinal_near_bound11 (s : Inputs) (n t u c a₀ logB logDen : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (pw (atNear s n t).geometry.scale (num 25)*logDen))
    (scalar : Γ ⊢[PRAAx] scalarRow11 (atNear s n t) u c n (nearRank n) logB logDen) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  have guards := cofinal_guards s n t large
  exact paired_near_power_bound11 config u c n a₀ (nearExponent t) t logB logDen
    srcF srcG guards.andE₂.andE₁ guards.andE₁
    guards.andE₂.andE₂.andE₁ (le_add_left (num 214*t) (num 62501)) hu smallScale smallPlaces
    guards.andE₂.andE₂.andE₂.andE₁ (le_refl (toleranceExponent t)) logPositive logBound scalar

/-- **`near_bound_at_weight_base` from `T ≤ W + 11·U`** at the conductor and the weight base of the
selected far cutoff. -/
theorem near_bound_at_weight_base11 (s : Inputs) (n t u c a₀ M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (hM : Γ ⊢[PRAAx] le one M)
    (scalar : let config := atNear s n t
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] scalarRow11 config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus n
  have hq := selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces
  have weights := selected_weight_base s n t u c a₀ M q srcF srcG large hu smallScale smallPlaces hM
    hq.andE₁ hq.andE₂
  exact cofinal_near_bound11 s n t u c a₀ (logNumerator M q N) (logDenominator M N)
    srcF srcG large hu smallScale smallPlaces weights.andE₂.andE₁ weights.andE₂.andE₂.andE₂.andE₂.andE₂
    scalar

/-- **The cofinal near bound from `T ≤ W + 11·U`.** Beyond the cutoff floor, the positive part `E`
of the centred near remainder satisfies `n^t · E^(2t) ≤ D^(2t) · n` as soon as the cleared near and
far amounts at the computed places and the selected far cutoff satisfy `T ≤ W + 11·U`. Same
conclusion as `TerminalScalarReduction.near_bound_of_scalar`, which asks for `T ≤ W + 10·U`. -/
theorem near_bound_of_scalar11 (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (scalar : let config := atNear s n t
      let u := length (fixedPlaces s n t)
      let c := totalPlaceCount n
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] le (leftAmount config u c n (nearRank n) (logDenominator M N))
        (rightAmount config u c n (nearRank n) (logDenominator M N)+
          num 11*lossUnit config u c n (logNumerator M q N))) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t baseLarge (radix_room s n t large)
  exact near_bound_at_weight_base11 s n t (length (fixedPlaces s n t)) (totalPlaceCount n)
    config.geometry.scale M srcF srcG baseLarge ratio.andE₁ (le_refl _) ratio.andE₂ hM scalar

/-! ### At the cutoff coordinate of a packed input -/

/-- The scalar inequality `T ≤ W + 11·U` of `near_bound_of_scalar11` at the cutoff coordinate. -/
def scalarAtCutoff11 (s : Inputs) (t M : PTm 1) : Fm PTm 1 :=
  let n := cutoffCoordinate
  let config := atNear s n t
  let u := length (fixedPlaces s n t)
  let c := totalPlaceCount n
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus n
  le (leftAmount config u c n (nearRank n) (logDenominator M N))
    (rightAmount config u c n (nearRank n) (logDenominator M N)+
      num 11*lossUnit config u c n (logNumerator M q N))

/-- **The ten-version implies the eleven-version.** -/
theorem scalar11_of_scalar (s : Inputs) (t M : PTm 1)
    (h : Γ ⊢[PRAAx] scalarAtCutoff s t M) : Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  eleven_of_ten _ _ _ h

/-- The cofinal near bound at the cutoff coordinate from the eleven-version, under a guard `G`. -/
theorem packed_near_bound11 (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff11 s t M) :
    [G] ⊢[PRAAx] nearPower (movingSource s t) cutoffCoordinate t (var 0)
      (scalarAt (movingNeg s t) (var 0)) (scalarAt (movingPos s t) (var 0)) :=
  near_bound_of_scalar11 s cutoffCoordinate t M srcF srcG large hM scalar

/-- **The cofinal near bound at an arbitrary packed input from the eleven-version.** -/
theorem moving_power_at11 {n : ℕ} {Δ : List (Fm PTm n)} (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff11 s t M)
    (k x : PTm n) (guard : Δ ⊢[PRAAx] G.subst (fun _ => pairT k x)) :
    Δ ⊢[PRAAx] movingPower s t k x := by
  have moved := (packed_near_bound11 s t M G srcF srcG large hM scalar).subst (fun _ => pairT k x)
  simp only [subst_nearPower,subst_scalarAt,Syn.subst_var,cutoffCoordinate,subst_fstT] at moved
  have packed : [G.subst (fun _ => pairT k x)] ⊢[PRAAx]
      nearPower (movingSource s t) (fstT (pairT k x)) (scalarAt t (pairT k x)) (pairT k x)
        (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x)) := moved
  have opened : Δ ⊢[PRAAx] (G.subst (fun _ => pairT k x) ⟶
      nearPower (movingSource s t) (fstT (pairT k x)) (scalarAt t (pairT k x)) (pairT k x)
        (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x))) :=
    (Prf.impI packed).ofNil
  exact near_power_cutoff_congr _ _ _ _ _ _ _ (fst_pair k x) (opened.impE guard)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenCofinal
