import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeModelPrices

/-! # The least price for the projected test pairs of one lift

The finite correction and the two test multipliers are unchanged by
replacing an arbitrary denominator with the product of the largest
required prime powers. The same two test pairings supply nonvanishing
for the local projection checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (atIndex indexed)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def withMinimum : PriceInputs :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  {I with imageBound := I.projection.minimum (atIndex (quo o.rank two)) (atIndex (z.extent o)) (var 0)}

def localTests :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let n := quo o.rank two
  let N := atIndex (z.extent o)
  let c := atIndex z.clearing
  let M := (I.withMinimum s t B D z).imageBound
  I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
    (atIndex q₁) (atIndex q₂) (atIndex n) N c ⋏
  I.ram.observations I.ramMatrix I.ramExponent I.ramValue
    (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c ⋏
  le M (pw two (c*atIndex (digits s x t B p))) ⋏
  I.comparisonTests d s t B D r z v q₁ q₂

theorem local_of_lift (h : Γ ⊢[PRAAx] I.liftTests d s t B D r z v q₁ q₂) :
    Γ ⊢[PRAAx] I.localTests d s t B D r z v q₁ q₂ := by
  have price := h.andE₂.andE₂.andE₁
  have div := I.projection.minimum_dvd price.andE₁ h.andE₂.andE₂.andE₂.andE₁
  have small := dvd_le' (Common.pos_of_one_le (I.projection.minimum_pos _ _ _))
    div (Common.pos_of_one_le price.andE₁)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI (le_trans small price.andE₂)
    h.andE₂.andE₂.andE₂.andE₂))

theorem liftTests_of_sources {support : Fm PTm 1}
    (h : Γ ⊢[PRAAx] I.localTests d s t B D r z v q₁ q₂) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ (atIndex (quo o.rank two))
    (Δ ⊢[PRAAx] I.projection.sources (atIndex (atIndex (z.extent o)))) →
    (Δ ⊢[PRAAx] I.pairTestsWith d s t B D r z v q₁ q₂ support) →
    (Γ ⊢[PRAAx] (I.withMinimum s t B D z).liftTests d s t B D r z v q₁ q₂) := by
  intro x o Δ src pair
  have img := I.projection.tests_of_sources src pair.andE₂.andE₂
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI
    (.andI (I.projection.minimum_pos _ _ _) h.andE₂.andE₂.andE₁)
    (.andI img h.andE₂.andE₂.andE₂)))

#print axioms local_of_lift
#print axioms liftTests_of_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
