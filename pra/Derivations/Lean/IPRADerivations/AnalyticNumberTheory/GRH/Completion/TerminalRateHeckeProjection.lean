import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectedHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeValues

/-! # Projection and norm components at every lift

The same schedule that funds the norm supplies all clock inequalities
for the restricted projection. One common denominator per lift is
enough. Test matrices may vary with the pair and prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale Family Projection atIndex at_index indexed finiteValues index_column)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets periodAt)

variable {Γ : List (Fm PTm 1)}

theorem scheduled_projection (s : Inputs) (x t B D r : PTm 1) (z : Chart)
    (P : Projection 2) (d : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let n := quo o.rank two
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    (indexed Γ o.lifts ⊢[PRAAx] under d one (atIndex T) (ZT.ofNat (S.index.c*atIndex β))) →
    (indexed Γ o.lifts ⊢[PRAAx] P.tests (atIndex n) S.index.N d) →
    (indexed Γ o.lifts ⊢[PRAAx] (finiteValues P.scalar).each S.index (atIndex n)
      (ZT.ofNat (atIndex β))) := by
  intro p o c K E T S n β price test
  have caps := norm_reserve s x t B p D r z left right srcF srcG large hB
  have hi : indexed Γ o.lifts ⊢[PRAAx] le one S.index.U := by
    have hu : Γ ⊢[PRAAx] le one S.U := OrderTactics.one_le_of_mul_left caps.andE₁
    simpa only [Scale.index,atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero]
      using at_index o.lifts hu
  have hm : indexed Γ o.lifts ⊢[PRAAx] le one (atIndex c.mesh) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero]
      using at_index o.lifts caps.andE₂.andE₁
  have hl : indexed Γ o.lifts ⊢[PRAAx] le (atIndex c.mesh*S.index.N) (atIndex c.horizon) := by
    have h : Γ ⊢[PRAAx] le (c.mesh*S.N) c.horizon := caps.andE₂.andE₂.andE₁
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul] using at_index o.lifts h
  refine P.height (index_column c.mesh c.horizon) hi hm hl ?_ test
  change _ ⊢[PRAAx] under d one (atIndex (S.U*fact c.horizon)) _ at price
  simpa only [Scale.index,atIndex,scalarAt,PTm.subst_mul,fact,subst_ap2,PTm.subst_zero] using price

def mainRows (A : NormInput) (P : Projection 2) (aux pair ram : Family) : InverseRows :=
  ⟨finiteValues A.values,finiteValues P.scalar,aux,pair,ram⟩

theorem scheduled_main (s : Inputs) (x t B D r : PTm 1) (z : Chart)
    (A : NormInput) (P : Projection 2) (aux pair ram : Family) (d units : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let n := quo o.rank two
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    (indexed (indexed Γ o.lifts) (atIndex n) ⊢[PRAAx] A.checks S (length o.places) f
      o.base (offWeight x o.far o.base) (auxiliaryRank x) (pw x (num 34)) (fact o.far)
      c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E) →
    (indexed Γ o.lifts ⊢[PRAAx] under d one (atIndex T) (ZT.ofNat (S.index.c*atIndex β))) →
    (indexed Γ o.lifts ⊢[PRAAx] P.tests (atIndex n) S.index.N d) →
    (indexed Γ o.lifts ⊢[PRAAx] aux.each S.index (atIndex n) (ZT.ofNat (atIndex o.far*atIndex T)) ⋏
      pair.each S.index (atIndex n) (ZT.ofNat (two*atIndex β+units)) ⋏
      ram.each S.index (num 5*atIndex o.lifts) (ZT.ofNat (atIndex o.far*atIndex T))) →
    (indexed Γ o.lifts ⊢[PRAAx] (mainRows A P aux pair ram).tests S.index (atIndex n)
      (atIndex o.lifts) (atIndex o.far) (atIndex T) (atIndex β) (atIndex J) units) := by
  intro p o c K f E T S n β J norm price test rest
  exact .andI (scheduled_norm s x t B D r z A left right srcF srcG large hB norm)
    (.andI (scheduled_projection s x t B D r z P d left right srcF srcG large hB price test) rest)

#print axioms scheduled_projection
#print axioms scheduled_main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
