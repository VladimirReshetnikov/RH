import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexedValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePairings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRatio

/-! # Five finite rows at a scheduled lift

The two ramified families use a single denominator and independent
dyadic errors. The other three terms are the norm, the projected
pairing and the quotient of the two test pairings. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder paired_positive)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds cofinalBase farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedPrimeHeight (Scale Projection atIndex indexed finiteValues indexed_local_height
  localAllowance multiplierPrice smallOrder)
open TerminalDeterminantProduct (units)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets periodAt)

variable {Γ : List (Fm PTm 1)}

theorem paired_small (s : Inputs) (x t q p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    Γ ⊢[PRAAx] smallOrder (pairedOrder q p (num 4)) (farCutoff s x t) :=
  .andI (paired_positive _ hq hp) (paired_fits s x t q p srcF srcG large qwin pwin)

def twoAllowances (S : Scale) (u w : PTm 2) (H m n : PTm 1) :=
  localAllowance (reciprocal u) (atIndex n) S.index.N S.index.c (atIndex H) ⋏
  localAllowance w (num 5*atIndex m) S.index.N S.index.c (atIndex H)

theorem scheduled_ratio_rows (s : Inputs) (x t B D r : PTm 1) (z : Chart)
    (A : NormInput) (P : Projection 2) (u w : PTm 2) (d g H Q : PTm 1) (ζ : ZT 1)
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
    let U := E*allUnits o S.w o.far (var 0)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex n)
    (Γ ⊢[PRAAx] le o.far p) →
    (Γ ⊢[PRAAx] smallOrder H o.far) →
    (Δ ⊢[PRAAx] twoAllowances S u w H o.lifts n) →
    (Λ ⊢[PRAAx] A.checks S (length o.places) f o.base (offWeight x o.far o.base)
      (auxiliaryRank x) (pw x (num 34)) (fact o.far) c.mesh c.horizon
      (periodAt s x t D c.mesh c.horizon) E) →
    (Δ ⊢[PRAAx] under Q one (atIndex T) (ZT.ofNat (S.index.c*atIndex β))) →
    (Δ ⊢[PRAAx] P.tests (atIndex n) S.index.N Q) →
    (Λ ⊢[PRAAx] multiplierPrice S.index.index (multiply d g)
      (atIndex (atIndex c.mesh)) (atIndex (two*atIndex β)) ζ) →
    (Λ ⊢[PRAAx] Projection.pairedTests S.index.index P u (sndB (sndB (units o)))
      d g (atIndex (atIndex (fact o.far)))) →
    (Δ ⊢[PRAAx] (ratioRows A P u w).tests S.index (atIndex n) (atIndex o.lifts)
      (atIndex o.far) (atIndex T) (atIndex β) (atIndex J) (atIndex U)) := by
  intro p o c K f E T S n β U J Δ Λ hp size tests norm price image scalar pair
  have caps := norm_reserve s x t B p D r z left right srcF srcG large hB
  have cut := cofinal_cutoff_bounds s x t srcF srcG large
  have far : Γ ⊢[PRAAx] le two o.far :=
    le_trans (le_base_pw (pw_one_le (le_trans (Common.one_le_succ _) cut.andE₁) two))
      cut.andE₂.andE₂.andE₂.andE₁
  have row₁ := indexed_local_height (s := S) (M := c.mesh) (L := c.horizon)
    (X := o.far) (m := o.lifts) (n := atIndex n) (t := reciprocal u)
    rfl rfl caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂.andE₁ far size tests.andE₁
  have row₂ := indexed_local_height (s := S) (M := c.mesh) (L := c.horizon)
    (X := o.far) (m := o.lifts) (n := num 5*atIndex o.lifts) (t := w)
    rfl rfl caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂.andE₁ far size tests.andE₂
  have res := scheduled_pairings s x t B D r z P u d g ζ left right srcF srcG large hB hp scalar pair
  exact scheduled_main s x t B D r z A P (finiteValues (reciprocal u))
    (finiteValues (P.residual u)) (finiteValues w) Q (atIndex U) left right srcF srcG large hB
    norm price image (.andI row₁ (.andI res row₂))

#print axioms paired_small
#print axioms scheduled_ratio_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
