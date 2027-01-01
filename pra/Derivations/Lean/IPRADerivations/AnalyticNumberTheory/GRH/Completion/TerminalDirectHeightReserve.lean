import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomCubic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectedColumn

/-! # The short-column charge from six dyadic bounds

Count a factor once for each occurrence in the squared column energy.
The level reserve pays the resulting binary length before multiplying
by the number of short columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow unit_mul_bound)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDirectBound (energy)
open TerminalGainCofinalSource (data)
open TerminalLiftSamples (directCost)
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

theorem observed_short (s : Inputs) (t B u : PTm 1) (d : Data 1) (h : Heights)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (bits : Γ ⊢[PRAAx] le (u*binaryLength (energy d.rows d.classes d.coordinates d.group h.entries h.filling))
      (u*(num 1000000*directRoom s t B))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat u*ZT.ofNat (directCost d h (denominator s cutoffCoordinate t B)))
      (ZT.ofNat u*auxiliary s t B) := by
  let z := data s cutoffCoordinate t B zero
  let D := denominator s cutoffCoordinate t B
  have paid := cubic_room s cutoffCoordinate t B zero right sources.andE₁ sources.andE₂ large hB
  unfold directRoom at bits
  ipra_zle [auxiliary,directCost] 𝔞 D*sl bits + 𝔞 (u*rankFactor z.far z.base)*sl paid

theorem observed_short_of_caps (s : Inputs) (t B u : PTm 1) (d : Data 1) (h : Heights)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let cap := pw two (directRoom s t B)
    (Γ ⊢[PRAAx] le d.rows cap) → (Γ ⊢[PRAAx] le d.classes cap) →
    (Γ ⊢[PRAAx] le d.coordinates cap) → (Γ ⊢[PRAAx] le d.group cap) →
    (Γ ⊢[PRAAx] le h.entries cap) → (Γ ⊢[PRAAx] le h.filling cap) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat u*ZT.ofNat (directCost d h (denominator s cutoffCoordinate t B)))
      (ZT.ofNat u*auxiliary s t B)) := by
  intro cap rows classes coords group entries filling
  apply observed_short s t B u d h right sources large hB
  have v := unit_mul_bound coords (unit_mul_bound filling
    (unit_mul_bound group (unit_mul_bound entries entries)))
  have e := unit_mul_bound (unit_mul_bound rows classes) (unit_mul_bound v v)
  refine mul_le_mul_left u (le_trans (binary_length_le_of_le_pow _ _ e) ?_)
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (directRoom s t B)
    (show Γ ⊢[PRAAx] le (num 12) (num 1000000) by ipra_le!))

#print axioms observed_short
#print axioms observed_short_of_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
