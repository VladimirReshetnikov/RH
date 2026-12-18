import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeImageBits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeImagePrice

/-! # Charge the projected images to the scheduled allowance

Use the local operators on the very same rows as the pairings.
Their three valuation terms pay the least common denominator at
each lift, including the contribution of all primes below the
chart horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Projection atIndex at_index indexed)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def imageOperators (A H : PTm 1) (C W : PTm 2) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let idx := fun t => atIndex (atIndex t)
  I.projection.cappedOperators (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount (auxiliaryRank x))) (idx z.clearing) C W

theorem liftTests_of_capped {support : Fm PTm 1} (A H : PTm 1) (C W : PTm 2)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let n := atIndex (quo o.rank two)
    let N := atIndex (z.extent o)
    let c := atIndex z.clearing
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ n
    (Γ ⊢[PRAAx] le one A ⋏ le A (pw two (defectBits o.base))) →
    (Γ ⊢[PRAAx] le one H ⋏ le H (pw two (classBits x))) →
    (Λ ⊢[PRAAx] I.imageOperators s t B D z A H C W) →
    (Λ ⊢[PRAAx] I.pairTestsWith d s t B D r z v q₁ q₂ support) →
    (Δ ⊢[PRAAx] I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
      (atIndex q₁) (atIndex q₂) n N c) →
    (Δ ⊢[PRAAx] I.ram.observations I.ramMatrix I.ramExponent I.ramValue
      (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c) →
    (Δ ⊢[PRAAx] I.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] (I.withMinimum s t B D z).liftTests d s t B D r z v q₁ q₂) := by
  intro x o n N c Δ Λ inputA inputH op pair aux ram comp
  let L := defectFactor o.placeCount o.lifts
  let u := twistCount (auxiliaryRank x)
  let X := defectBits o.base
  let Y := classBits x
  let Z := digits s x t B (level s x t D)
  have bits := image_bits s x t B (level s x t D) right srcF srcG large hB
  have a : Δ ⊢[PRAAx] le one (atIndex A) ⋏ le (atIndex A) (pw two (atIndex X)) := by
    simpa only [atIndex,scalarAt,Fm.subst_and,subst_le,pw,subst_ap2,two,one,
      PTm.subst_succ,PTm.subst_zero] using at_index o.lifts inputA
  have h : Δ ⊢[PRAAx] le one (atIndex H) ⋏ le (atIndex H) (pw two (atIndex Y)) := by
    simpa only [atIndex,scalarAt,Fm.subst_and,subst_le,pw,subst_ap2,two,one,
      PTm.subst_succ,PTm.subst_zero] using at_index o.lifts inputH
  have cost : Δ ⊢[PRAAx] le one (atIndex o.rank) ⋏
      le (atIndex L*atIndex X + atIndex o.rank*(atIndex Y+two*atIndex u))
        (atIndex o.rank*atIndex Z) := by
    simpa only [atIndex,scalarAt,Fm.subst_and,subst_le,PTm.subst_add,PTm.subst_mul,two,one,
      PTm.subst_succ,PTm.subst_zero] using at_index o.lifts bits
  have price := Projection.minimum_of_capped (c := c) cost.andE₁ a.andE₁ h.andE₁ a.andE₂ h.andE₂
    cost.andE₂ op pair.andE₂.andE₂
  exact .andI aux (.andI ram (.andI (.andI (I.projection.minimum_pos _ _ _) price.andE₁)
    (.andI price.andE₂ comp)))

#print axioms liftTests_of_capped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
