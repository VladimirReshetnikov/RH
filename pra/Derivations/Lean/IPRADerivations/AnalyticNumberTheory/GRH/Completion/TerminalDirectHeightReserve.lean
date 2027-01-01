import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomCubic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectedColumn

/-! # A fixed short-column charge

The level reserve pays for a fixed squared norm bound. Two factors
come from the dimensions and ten from the squared entry size. This
allows either direct estimates or the six separate height bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow unit_mul_bound)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLiftSamples (directEnergy)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (units)
open TerminalRateClearing (denominator)
open TerminalRateObservations (Heights)
open TerminalRateProjectedColumn (auxiliary)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def directRoom (s : Inputs) (t B : PTm 1) :=
  let z := data s cutoffCoordinate t B zero
  rankFactor z.far z.base*units z

def energyCap (s : Inputs) (t B : PTm 1) :=
  pw two (num 12*directRoom s t B)

def radiusCap (s : Inputs) (t B : PTm 1) :=
  pw two (num 5*directRoom s t B)

theorem observed_short (s : Inputs) (t B u Q : PTm 1)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (bits : Γ ⊢[PRAAx] le (u*binaryLength Q)
      (u*(num 1000000*directRoom s t B))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat u*ZT.ofNat (denominator s cutoffCoordinate t B*binaryLength Q))
      (ZT.ofNat u*auxiliary s t B) := by
  let z := data s cutoffCoordinate t B zero
  let D := denominator s cutoffCoordinate t B
  have paid := cubic_room s cutoffCoordinate t B zero right sources.andE₁ sources.andE₂ large hB
  unfold directRoom at bits
  ipra_zle [auxiliary] 𝔞 D*sl bits + 𝔞 (u*rankFactor z.far z.base)*sl paid

theorem observed_cap (s : Inputs) (t B u : PTm 1)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] zle (ZT.ofNat u*ZT.ofNat (denominator s cutoffCoordinate t B*binaryLength (energyCap s t B)))
      (ZT.ofNat u*auxiliary s t B) := by
  apply observed_short s t B u _ right sources large hB
  refine mul_le_mul_left u (le_trans (binary_length_le_of_le_pow _ (num 12*directRoom s t B) (le_refl _)) ?_)
  exact mul_le_mul_right (directRoom s t B) (by ipra_le!)

theorem energy_of_radius (s : Inputs) (t B b c : PTm 1)
    (rows : Γ ⊢[PRAAx] le b (pw two (directRoom s t B)))
    (classes : Γ ⊢[PRAAx] le c (pw two (directRoom s t B))) :
    Γ ⊢[PRAAx] le ((b*c)*(radiusCap s t B*radiusCap s t B)) (energyCap s t B) := by
  have v : Γ ⊢[PRAAx] le (radiusCap s t B) (pw two (num 5*directRoom s t B)) := le_refl _
  have e := unit_mul_bound (unit_mul_bound rows classes) (unit_mul_bound v v)
  unfold energyCap
  exact le_congr (.eqRefl _) (congrPw (.eqRefl _) (by ipra_ring)) e

theorem energy_of_caps (s : Inputs) (t B : PTm 1) (d : Data 1) (h : Heights) :
    let cap := pw two (directRoom s t B)
    (Γ ⊢[PRAAx] le d.rows cap) → (Γ ⊢[PRAAx] le d.classes cap) →
    (Γ ⊢[PRAAx] le d.coordinates cap) → (Γ ⊢[PRAAx] le d.group cap) →
    (Γ ⊢[PRAAx] le h.entries cap) → (Γ ⊢[PRAAx] le h.filling cap) →
    (Γ ⊢[PRAAx] le (directEnergy d h) (energyCap s t B)) := by
  intro cap rows classes coords group entries filling
  have v := unit_mul_bound coords (unit_mul_bound filling
    (unit_mul_bound group (unit_mul_bound entries entries)))
  have e := unit_mul_bound (unit_mul_bound rows classes) (unit_mul_bound v v)
  unfold energyCap
  exact le_congr (.eqRefl _) (congrPw (.eqRefl _) (by ipra_ring)) e

#print axioms observed_short
#print axioms observed_cap
#print axioms energy_of_radius
#print axioms energy_of_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
