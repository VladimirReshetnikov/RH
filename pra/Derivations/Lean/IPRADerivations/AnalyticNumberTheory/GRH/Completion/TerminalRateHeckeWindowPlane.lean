import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClassLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeModelPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneTests

/-! # Simultaneous realization of the local height budgets

The metric on a rational plane realizes the entire mixed projection
allowance. The auxiliary and ramified slots use the same integer with
the two level orders. These are free choices of comparison data.
The comparison against the original rows remains an explicit hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder paired_positive)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimePowerDyadic (mixed mixed_pos mixed_small subst_mixed allowance allowance_pos)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Projection atIndex at_index indexed repeatTerm repeat_allowance)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ O J : PTm 1)

def windowCharge :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ (cofinalBase s x t) a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  mixed (atIndex (z.extent o)) (atIndex A) (atIndex H) (atIndex (defectFactor o.placeCount o.lifts))
    (atIndex o.rank) (atIndex (twistCount a)) (atIndex z.clearing)

def windowReference :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  let c := atIndex z.clearing
  allowance (atIndex (z.extent o)) (atIndex (pairedOrder q₁ q₂ (num 4))) c c

def withPlane : PriceInputs :=
  let Q := windowCharge s t B D z q₁ q₂ O J
  let T := windowReference s t B D z q₁ q₂
  let u := natCode (repeatTerm T)
  { I with
    projection := Projection.repeatedPlane Q T
    auxValue := u
    ramValue := reciprocal u
    scaleLeft := natCode one
    scaleRight := natCode one
    offset := zero
    imageBound := Q }

theorem window_reference_positive
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
    indexed Γ o.lifts ⊢[PRAAx] le one (windowReference s t B D z q₁ q₂) := by
  intro o
  refine allowance_pos _ _ _ ?_
  simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero]
    using at_index o.lifts (paired_positive (num 4) hq hp)

theorem tests_of_plane
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (odd : Γ ⊢[PRAAx] classBound O cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound J cutoffCoordinate) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let P := I.withPlane s t B D z q₁ q₂ O J
    let n := quo o.rank two
    let N := atIndex (z.extent o)
    let c := atIndex z.clearing
    Δ ⊢[PRAAx] twoAllowances (scale o z one one one one) P.auxValue P.ramValue
      (pairedOrder q₁ q₂ (num 4)) o.lifts n ⋏
      (le one P.imageBound ⋏ le P.imageBound (pw two (c*atIndex (digits s x t B (level s x t D))))) ⋏
      P.projection.tests (atIndex n) N P.imageBound := by
  intro x o Δ P _ _ _
  let a := auxiliaryRank x
  let L := defectFactor o.placeCount o.lifts
  let u := twistCount a
  let n := atIndex (quo o.rank two)
  let N := atIndex (z.extent o)
  let c := atIndex z.clearing
  have ah := defect_input s x t B (level s x t D) q₁ q₂ srcF srcG large hB hq hp qwin pwin
  have hh := class_input s x t q₁ q₂ O J srcF srcG large hq hp qwin pwin odd classes
  have bits := image_bits s x t B (level s x t D) right srcF srcG large hB
  have small := mixed_small (z.extent o) L u z.clearing bits.andE₁ ah.andE₁ hh.andE₁
    ah.andE₂ hh.andE₂ bits.andE₂
  have price : Δ ⊢[PRAAx] le P.imageBound (pw two (c*atIndex (digits s x t B (level s x t D)))) := by
    have bound := at_index o.lifts small
    simp only [subst_le,subst_mixed,pw,subst_ap2,PTm.subst_mul,two,one,PTm.subst_succ,
      PTm.subst_zero] at bound
    exact bound
  have high {y : PTm 1} (h : Γ ⊢[PRAAx] le one y) : Δ ⊢[PRAAx] le one (atIndex y) := by
    simpa only [Δ,atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts h
  have order := high (paired_positive (num 4) hq hp)
  have tests := Projection.repeated_tests (scale o z one one one one).index n
    (atIndex L) (atIndex o.rank) (atIndex u) (high ah.andE₁) (high hh.andE₁)
    (window_reference_positive s t B D z q₁ q₂ hq hp)
  exact .andI (.andI (repeat_allowance n N c order)
    (repeat_allowance (num 5*atIndex o.lifts) N c order))
    (.andI (.andI (mixed_pos _ _ _ _ _ _ _) price) tests)

theorem allowanceTests_of_plane
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (odd : Γ ⊢[PRAAx] classBound O cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound J cutoffCoordinate) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let P := I.withPlane s t B D z q₁ q₂ O J
    (Δ ⊢[PRAAx] P.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] P.allowanceTests d s t B D r z v q₁ q₂) := by
  intro x o Δ P comp
  have h := I.tests_of_plane s t B D z q₁ q₂ O J right srcF srcG large hB hq hp qwin pwin odd classes
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂ comp))

#print axioms tests_of_plane
#print axioms window_reference_positive
#print axioms allowanceTests_of_plane

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
