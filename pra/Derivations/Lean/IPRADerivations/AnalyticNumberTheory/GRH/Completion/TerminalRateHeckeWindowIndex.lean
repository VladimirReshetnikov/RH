import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowRowSpan
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionIndex

/-! # The two-prime comparison from a difference of local indices

Compute the optimal operator internally from the target, image and
tests. A flag provides one sufficient bound for this index, but is
unnecessary for applying the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Projection atIndex indexed)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open private indexed_rank from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowTotal

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def windowIndex (O J : PTm 1) (U T h : PTm 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.indexTests (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) U T h

theorem windowIndex_of_rowSpan (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Λ := indexed (indexed Γ o.lifts) (atIndex (quo o.rank two))
    (Λ ⊢[PRAAx] I.windowRowSpan s t B D z q₁ q₂ O J U T h F X) →
    (Λ ⊢[PRAAx] I.windowIndex s t B D z q₁ q₂ O J U T h) := by
  intro x o Λ flags
  exact Projection.indexTests_of_rows (indexed_rank s t B D right srcF srcG large hB) flags

theorem liftTests_of_index {support : Fm PTm 1} (O J : PTm 1) (U T h : PTm 2)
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
    let n := atIndex (quo o.rank two)
    let N := atIndex (z.extent o)
    let c := atIndex z.clearing
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ n
    let R := I.projection.excluded U T h
    let w := h*I.projection.b
    (Λ ⊢[PRAAx] I.windowIndex s t B D z q₁ q₂ O J U T h) →
    (Λ ⊢[PRAAx] I.pairTestsWith d s t B D r z v q₁ q₂ support) →
    (Δ ⊢[PRAAx] I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
      (atIndex q₁) (atIndex q₂) n N c) →
    (Δ ⊢[PRAAx] I.ram.observations I.ramMatrix I.ramExponent I.ramValue
      (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c) →
    (Δ ⊢[PRAAx] I.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] ((I.withKernel R w).withMinimum s t B D z).liftTests d s t B D r z v q₁ q₂) := by
  intro x o n N c Δ Λ R w test pair aux ram comp
  exact (I.withKernel R w).liftTests_of_window d s t B D r z v q₁ q₂ O J
    (I.withKernel R w).projection.optimalEntry zero right srcF srcG large hB hq hp qwin pwin odd classes
    (Projection.capped_of_index test) pair aux ram comp

#print axioms windowIndex_of_rowSpan
#print axioms liftTests_of_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
