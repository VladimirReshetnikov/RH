import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormReserve

/-! # The main-pair norm test on the scheduled chart

The inner context is indexed by a main pair and a lift. The weight
comparison uses the one-based lift index. The ambient chart determines
the rank, period, logarithm precision and denominator budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonnegativeTail)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex at_index indexed finiteValues clearedValues clearingMesh index_column)
open TerminalGainArchCofinal (level)
open TerminalGainArchJetRowFold (subst_jet)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets periodAt)

variable {Γ : List (Fm PTm 1)}

structure NormInput where
  values : PTm 2
  marked : PTm 2
  rest : PTm 2
  halfRank : PTm 1
  multiplier : PTm 1
  emptyNum : PTm 1
  emptyDen : PTm 1
  mainNum : PTm 1
  mainDen : PTm 1
  common : ZT 1

def NormInput.checks (p : NormInput) (s : Scale) (u f b w r X Y M L V E : PTm 1) :=
  let idx := fun t => atIndex (atIndex t)
  let j := succ (fstT (sndT (var 0 : PTm 1)))
  let z := p.halfRank
  let q := p.multiplier
  let S := s.index.index
  le z (idx r) ⋏ weightFloor p.marked (idx u) (var 0) (idx b) j (idx r) ⋏
    weightFloor p.rest (monus (idx f) (idx u)) (var 0) (idx w) j (idx r) ⋏
    normComparison q p.emptyNum p.emptyDen p.mainNum p.mainDen (S.U*S.F) (idx X) (idx f)
      (idx Y*mainJets p.marked p.rest (idx u) (idx f) (var 0) z
        (idx M) (idx L) (idx E) (idx V)) p.common ⋏
    nonnegativeTail q S.N ⋏ clearedValues S p.values q ⋏ clearingMesh S p.values q (idx M)

theorem norm_at_lift (p : NormInput) (s : Scale) (m n u f b w r X Y M L V E β : PTm 1)
    (hw : s.w = column M L) (hf : s.F = fact L)
    (paid : Γ ⊢[PRAAx] le one (s.U*s.F) ⋏ le one M ⋏ le (M*s.N) L ⋏
      le (num 5) r ⋏ le ((X+num 8*f+one)*(s.U*s.F)) β)
    (h : indexed (indexed Γ m) (atIndex n) ⊢[PRAAx] p.checks s u f b w r X Y M L V E) :
    indexed Γ m ⊢[PRAAx] (finiteValues p.values).each s.index (atIndex n)
      (ZT.ofNat (atIndex β)-ZT.ofNat (atIndex (Y*(u*jet M L E V b+monus f u*jet M L E V w)))) := by
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have idx : s.index.F = fact (atIndex L) := by
    change atIndex s.F = _
    rw [hf]
    simp only [atIndex,scalarAt,fact,subst_ap2,PTm.subst_zero]
  have charge : indexed Γ m ⊢[PRAAx] le one (s.index.U*s.index.F) ⋏ le one (atIndex M) ⋏
      le (atIndex M*s.index.N) (atIndex L) ⋏ le (num 5) (atIndex r) ⋏
      le ((atIndex X+num 8*atIndex f+one)*(s.index.U*s.index.F)) (atIndex β) := by
    simpa only [Scale.index,atIndex,scalarAt,Fm.subst_and,subst_le,PTm.subst_mul,
      PTm.subst_add,PTm.subst_num,one,PTm.subst_succ,PTm.subst_zero] using at_index m paid
  have fee := charge.andE₂.andE₂
  have cols := h.andE₂.andE₂
  have prime := cols.andE₂.andE₂
  have price := norm_family col idx p.values p.marked p.rest p.multiplier
    p.emptyNum p.emptyDen p.mainNum p.mainDen p.halfRank (succ (fstT (sndT (var 0))))
    (atIndex u) (atIndex f) (atIndex b) (atIndex w) (atIndex r) (atIndex X) (atIndex Y)
    (atIndex V) (atIndex E) (atIndex β) p.common charge.andE₁ charge.andE₂.andE₁ fee.andE₁
    fee.andE₂.andE₁ fee.andE₂.andE₂ h.andE₁ h.andE₂.andE₁ cols.andE₁ cols.andE₂.andE₁
    prime.andE₁ prime.andE₂.andE₁ prime.andE₂.andE₂
  simpa only [atIndex,scalarAt,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_jet] using price

theorem scheduled_norm (s : Inputs) (x t B D r : PTm 1) (z : Chart) (A : NormInput)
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
    (indexed Γ o.lifts ⊢[PRAAx] (finiteValues A.values).each S.index (atIndex n)
      (ZT.ofNat (atIndex β)-ZT.ofNat (atIndex J))) := by
  intro p o c K f E T S n β J h
  exact norm_at_lift A S o.lifts n (length o.places) f o.base (offWeight x o.far o.base)
    (auxiliaryRank x) (pw x (num 34)) (fact o.far) c.mesh c.horizon
    (periodAt s x t D c.mesh c.horizon) E β rfl rfl
    (norm_reserve s x t B p D r z left right srcF srcG large hB) h

#print axioms norm_at_lift
#print axioms scheduled_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
