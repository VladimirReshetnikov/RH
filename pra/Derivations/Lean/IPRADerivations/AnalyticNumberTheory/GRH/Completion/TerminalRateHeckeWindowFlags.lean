import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowImages
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionUniform

/-! # One local operator per flag quotient at the two level primes

Each chosen diagonal entry pays the class and defect contributions
plus the dyadic error. The flag construction supplies the common
clearing operator and its determinant bound at every paired index. -/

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
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Projection atIndex indexed at_index)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def windowFlags (O J : PTm 1) (F : Projection.FlagData 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.uniformFlags (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) F

theorem liftTests_of_flags {support : Fm PTm 1} (O J : PTm 1) (F : Projection.FlagData 2)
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
    (Λ ⊢[PRAAx] I.windowFlags s t B D z q₁ q₂ O J F) →
    (Λ ⊢[PRAAx] I.pairTestsWith d s t B D r z v q₁ q₂ support) →
    (Δ ⊢[PRAAx] I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
      (atIndex q₁) (atIndex q₂) n N c) →
    (Δ ⊢[PRAAx] I.ram.observations I.ramMatrix I.ramExponent I.ramValue
      (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c) →
    (Δ ⊢[PRAAx] I.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] (I.withMinimum s t B D z).liftTests d s t B D r z v q₁ q₂) := by
  intro x o n N c Δ Λ flags pair aux ram comp
  have k := (image_bits s x t B (level s x t D) right srcF srcG large hB).andE₁
  have k₁ : Δ ⊢[PRAAx] le one (atIndex o.rank) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts k
  have k₂ : Λ ⊢[PRAAx] le one (atIndex (atIndex o.rank)) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index n k₁
  exact I.liftTests_of_window d s t B D r z v q₁ q₂ O J (I.projection.flagEntry F) F.W
    right srcF srcG large hB hq hp qwin pwin odd classes
    (Projection.capped_of_uniform k₂ flags) pair aux ram comp

#print axioms liftTests_of_flags

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
