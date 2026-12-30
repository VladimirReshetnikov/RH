import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairSaving
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicFactorialRange

/-! # The jet term from the missing columns fits one unit per place

At the principal clock the harmonic estimate for each jet is at most
31 times the quadratic bound in the base. The far cutoff dominates
the lift count times the source rank, so the rank fraction absorbs
this bound for the columns in the gap. -/

set_option autoImplicit false
set_option maxHeartbeats 6750000
set_option maxRecDepth 66100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open HarmonicBinaryLength (factorial_pair_range)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (fixed_scale_separation)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPlaceWeights (offWeight)
open Products (fact)
open TerminalGainArchActualPrice (horizonDemand periodDemand)
open TerminalLongFormBudget (rankFactor)
open TerminalRateDirection (periodAt jets)
open TerminalRateHeckeBudget (rank_sixth)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

theorem jet_quadratic
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let z := principalData q q.tailOrder one
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let D := fieldDiscriminant s
    let B := w.factors.precision q
    let c := w.factors.price q
    let J := jets s x t B D c.mesh c.horizon
    Γ ⊢[PRAAx] le J ((num 30+one)*E*fact c.horizon*f*z.base*z.base) := by
  intro s x t z f E D B c J
  let M := c.mesh
  let L := c.horizon
  let V := periodAt s x t D M L
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have disc := (field_of_supply q q.tailOrder hN).impI.ofNil.impE guard
  have places := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x :=
    le_trans (le_add_right _ _) guard.andE₂.andE₂
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [show s.leftModulus = num 18480 from query_modulus q]
    exact dvd_self' (Common.succ_pos (num 18479))
  have bounds := w.principal_bounds q hN guard
  have clock := w.factors.price_window q guard
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have cert := TerminalRateSelected.selected s x t B D src.andE₁ src.andE₂ guard.andE₂.andE₂
    orig guard.andE₂.andE₁ disc.andE₁ disc.andE₂.andE₁
  have demand : Γ ⊢[PRAAx] le (M*periodDemand s x t) L :=
    le_trans (mul_le_mul_left M (show Γ ⊢[PRAAx] le (periodDemand s x t) (horizonDemand s x t D)
      by ipra_le! using [horizonDemand])) clock.andE₂.andE₂.andE₂.andE₂
  have period := TerminalGainArchCofinalPeriod.at_level s x t B D M L src.andE₁ src.andE₂
    principal orig hB clock.andE₁ disc.andE₂.andE₁ cert.andE₁ bounds.andE₂.andE₁ demand
  have hv : Γ ⊢[PRAAx] le V (num 30*E*logNum M (fact L) z.base) :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) period.andE₂.andE₂
  have hu := (cofinal_count_bounds s x t places src.andE₁.andE₁ (modulus_six q)).andE₂
  have small := (TerminalGainCofinalSource.geometry s x t one (fieldPrime s t)
    src.andE₁ src.andE₂ places (le_refl _)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact factorial_pair_range (length z.places) f (offWeight x z.far z.base) hu small hv

theorem jet_gap (r v : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let z := principalData q q.tailOrder one
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let c := w.factors.price q
    let J := jets s x t (w.factors.precision q) (fieldDiscriminant s) c.mesh c.horizon
    (Γ ⊢[PRAAx] le (rankFactor z.far z.base*monus v r) r) →
    (Γ ⊢[PRAAx] le (monus v r*z.lifts*z.rank*J) (r*E*fact c.horizon*f*z.base)) := by
  intro s x t z f E c J gap
  let b := z.base
  let N := z.far
  let m := z.lifts
  let k := z.rank
  let F := fact c.horizon
  let d := monus v r
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have high := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have sep := fixed_scale_separation s x t one src.andE₁ src.andE₂ high (le_refl _)
  have geo := TerminalGainCofinalSource.geometry s x t one (fieldPrime s t)
    src.andE₁ src.andE₂ high (le_refl _)
  have xm : Γ ⊢[PRAAx] le m x :=
    Common.le_of_sq_le (le_trans geo.andE₂.andE₂.andE₁ (mul_le_mul_right x geo.andE₁))
  have xk := rank_sixth s x t one (fieldPrime s t) src.andE₁ src.andE₂ high (le_refl _)
  have small : Γ ⊢[PRAAx] le (num 30+one) (pw x (num 3)) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 4 3).eqSymm
      (show Γ ⊢[PRAAx] le (num 30+one) (num 64) by ipra_le!))
      (pw_le_pw _ geo.andE₁)
  have packing : Γ ⊢[PRAAx] le ((num 30+one)*m*k) N := by
    refine le_trans (Common.mul_le_mul (Common.mul_le_mul small xm) xk) ?_
    refine le_trans ?_ sep.andE₂.andE₁
    refine le_trans ?_ (pw_le_pw_exp sep.andE₁
      (show Γ ⊢[PRAAx] le (num 10) (num 1000000) by ipra_le!))
    have powers : Γ ⊢[PRAAx] pw x (num 10) ≐ pw x (num 3)*x*pw x (num 6) :=
      (congrAp2 powF (show Γ ⊢[PRAAx] num 10 ≐ num 4+num 6 by ipra_ring) (.eqRefl x)).eqTrans
        ((pw_add _ _ _).eqTrans (congrMul (pw_succ x (num 3)) (.eqRefl _)))
    exact le_congr powers (.eqRefl _) (le_refl _)
  have first : Γ ⊢[PRAAx] le ((num 30+one)*m*k) (two*(N*N)) := by
    have hn : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le sep.andE₁ _) sep.andE₂.andE₁
    exact le_trans packing (le_congr (one_mul N) (mul_assoc two N N)
      (Common.mul_le_mul (Common.one_le_mul _ _ Common.one_le_two hn) (le_refl N)))
  have jet := w.jet_quadratic q hN guard
  ipra_le [rankFactor,d,F,b,N,m,k]
    𝔞 (d*m*k)*sl jet + 𝔞 (d*E*F*f*b*b)*sl first + 𝔞 (E*F*f*b)*sl gap

#print axioms jet_quadratic
#print axioms jet_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
