import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeModelPrices

/-! # Evaluate the rational norm rows at the selected places

Choose the rows before fixing the common mesh. Their contribution
to the pair tests is a single integer comparison and either
a prime-support test or a bound on the main numerator.
The projection and paired scalar use their original tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FactorialSupport (ratioBelow)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (atPair Projection Scale atIndex at_index indexed binaryPrice)
open TerminalDeterminantProduct (units)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (I : PriceInputs) (A : FlatRows) (d : NormModels)
  (s : Inputs) (t B D r : PTm 1) (z : Chart) (v q₁ q₂ : PTm 1)

def withFlat : PriceInputs :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  {I with norm := A.input s x q₁ q₂ o.base (offWeight x o.far o.base) z.clearing}

def flatPairsWith (support : Fm PTm 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let R := (I.withFlat A s t B D z q₁ q₂).reserved s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  let S' := S.index.index
  let Z := digits s x t B p
  A.comparisonWith s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E support ⋏
  binaryPrice S' (multiply I.scaleLeft I.scaleRight) (atIndex (pred (two*atIndex Z))) ⋏
  Projection.pairedTests S' I.projection I.auxValue (sndB (sndB (units o)))
    I.scaleLeft I.scaleRight (atIndex (atIndex (fact o.far)))

def flatPairs :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  I.flatPairsWith A d s t B D r z v q₁ q₂
    (lt (atPair (succ A.numerator)) (FlatRows.idx (z.extent o)))

def flatSupportedPairs :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  I.flatPairsWith A d s t B D r z v q₁ q₂
    (ratioBelow (atPair (succ A.numerator)) (atPair (succ A.denominator)) (FlatRows.idx (z.extent o)))

theorem pairTests_of_flat_with {support : Fm PTm 1}
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Λ := indexed (indexed Γ o.lifts) (atIndex (quo o.rank two))
    (Λ ⊢[PRAAx] I.flatPairsWith A d s t B D r z v q₁ q₂ support) →
    (Λ ⊢[PRAAx] (I.withFlat A s t B D z q₁ q₂).pairTestsWith d s t B D r z v q₁ q₂ support) := by
  intro x o Λ h
  let p := level s x t D
  let R := (I.withFlat A s t B D z q₁ q₂).reserved s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  have ht : Γ ⊢[PRAAx] le one (S.U*S.F) :=
    (norm_reserve s x t B p D r y left right sources.andE₁ sources.andE₂ large hB).andE₁
  have pair : Λ ⊢[PRAAx] le two (FlatRows.idx q₁) ⋏ le two (FlatRows.idx q₂) := by
    simpa only [Λ,FlatRows.idx,atIndex,scalarAt,Fm.subst_and,subst_le,two,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts (.andI hq hp))
  have ti : Λ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F) := by
    simpa only [Λ,Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts ht)
  have read := A.tested_with s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E
    pair.andE₁ pair.andE₂ ti h.andE₁
  exact .andI read h.andE₂

theorem pairTests_of_flat
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Λ := indexed (indexed Γ o.lifts) (atIndex (quo o.rank two))
    (Λ ⊢[PRAAx] I.flatPairs A d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] (I.withFlat A s t B D z q₁ q₂).pairTests d s t B D r z v q₁ q₂) :=
  I.pairTests_of_flat_with A d s t B D r z v q₁ q₂ left right sources large hB hq hp

theorem supportedPairs_of_flat
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Λ := indexed (indexed Γ o.lifts) (atIndex (quo o.rank two))
    (Λ ⊢[PRAAx] I.flatSupportedPairs A d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] (I.withFlat A s t B D z q₁ q₂).supportedPairs d s t B D r z v q₁ q₂) :=
  I.pairTests_of_flat_with A d s t B D r z v q₁ q₂ left right sources large hB hq hp

#print axioms supportedPairs_of_flat
#print axioms pairTests_of_flat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
