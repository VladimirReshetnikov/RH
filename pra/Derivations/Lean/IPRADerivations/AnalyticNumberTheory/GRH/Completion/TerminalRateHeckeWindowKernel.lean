import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowTotal
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionKernel

/-! # Use orthogonality equations as the source of the two-prime tests

The columns of U prescribe the excluded space for each pair and
prime. Compute the integral kernel basis and both coordinate maps.
The two test pairings and the comparison observations are unchanged. -/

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

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def withKernel (U b : PTm 2) : PriceInputs :=
  {I with projection := I.projection.orthogonalInputs U b}

def windowKernel (O J : PTm 1) (U h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.kernelFlags (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) U h F X

theorem liftTests_of_kernel {support : Fm PTm 1} (O J : PTm 1) (U h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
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
    (Λ ⊢[PRAAx] I.windowKernel s t B D z q₁ q₂ O J U h F X) →
    (Λ ⊢[PRAAx] I.pairTestsWith d s t B D r z v q₁ q₂ support) →
    (Δ ⊢[PRAAx] I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
      (atIndex q₁) (atIndex q₂) n N c) →
    (Δ ⊢[PRAAx] I.ram.observations I.ramMatrix I.ramExponent I.ramValue
      (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c) →
    (Δ ⊢[PRAAx] I.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] ((I.withKernel U h).withMinimum s t B D z).liftTests d s t B D r z v q₁ q₂) := by
  intro x o n N c Δ Λ flags pair aux ram comp
  exact (I.withKernel U h).liftTests_of_total d s t B D r z v q₁ q₂ O J
    (I.projection.sectionFlags U h F) X right srcF srcG large hB hq hp qwin pwin odd classes
    (Projection.total_of_kernel flags) pair aux ram comp

#print axioms liftTests_of_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
