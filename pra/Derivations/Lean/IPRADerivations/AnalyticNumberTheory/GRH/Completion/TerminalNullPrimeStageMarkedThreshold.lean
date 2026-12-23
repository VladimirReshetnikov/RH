import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageShortHit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSourceThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSupportedThreshold

/-! # The original threshold on the supported rows of a short hit

Use the source loss multiplier and coverage at rate zero. The
normalization pays the same denominator at every orbit address.
The support exponent and the depth of the stage are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent)
open PrimeRemainderPlaceWeights (offWeight)
open EvenPowerSupport (oriented supportCount)
open TerminalNullChoice.Stage (columnOffset)
open TerminalNullFrame (slotCost)
open TerminalNullFrame.SiteRead (tableBounds exactCounts orbitCodes)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)
open Totient (phi)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport
open private chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

namespace TerminalNullFrame.PrimeStage

variable {n : ℕ} (a : PrimeStage n)

def orbitLoss (L : PTm n) :=
  succ a.j * (phi a.D * leastExponent a.p L * monus a.h one)

def markedLower (L i W r V G Z : PTm n) :=
  let b := a.shortStage L i W
  let Q := phi a.D
  let c := slotCost a.p Q a.rank (a.traceDegree r V a.rank G Z)
  let m := leastExponent a.p L
  let H := oriented a.p a.D (orbitCodes a.p a.q a.D W m)
  let B := columnOffset a.m a.h a.j a.g
  let residual := m*(offWeight a.x a.N a.b+B)*supportCount a.p a.q (succ (two*i)) a.D H
  b.lower (c + Q*a.orbitLoss L) residual

end TerminalNullFrame.PrimeStage

namespace TerminalOriginalPrimeExponent.SourceData

variable (z : SourceData) {Γ : List (Fm PTm 1)}

def markedRoom (h j g : PTm 1) :=
  let L := z.lifts
  le (L*L*L) z.far ⋏ le (z.far*L*L*columnOffset z.rank h j g) (z.near*z.base)

theorem marked_threshold (p h j g t i W r V G Z : PTm 1)
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (bounds : Γ ⊢[PRAAx] z.stagePriceBounds h j g)
    (room : Γ ⊢[PRAAx] z.markedRoom h j g)
    (short : Γ ⊢[PRAAx] lt (pw p (two*i)) z.lifts) :
    let a := z.primeStage p .inert h j g zero t
    let Q := phi z.conductor
    (Γ ⊢[PRAAx] a.shortFacts z.lifts i W) →
    (Γ ⊢[PRAAx] tableBounds V r Q a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts Q a.rank) →
    (Γ ⊢[PRAAx] zle (z.primeThreshold p) (a.markedLower z.lifts i W r V G Z)) := by
  intro a Q facts columns hist
  let L := z.lifts
  let b := a.shortStage L i W
  let H := z.baseLogDen*z.baseLogDen
  let X := z.baseLogNum*z.baseLogNum
  let Y := inst2 z.signed.neg p (var 0)
  let R := liftMultiplier L p
  let M := oriented p z.conductor (orbitCodes p z.modulus z.conductor W (leastExponent p L))
  unfold stagePriceBounds at bounds
  ipra_rcases bounds as ⟨hq,hd,places,hL,_,hF,hN,sites,rankSize,scale,base,level,size,offset⟩
  have hp := le_of_lt (chosen_guards _ _ _ active).andE₂
  have ok := facts.andE₂.andE₁
  have early := facts.andE₂.andE₂.andE₁
  exact b.supported_threshold r V G Z L H X Y R zero (two*i) M ok rfl hq hd hp (.eqRefl _)
    short hN sites rankSize scale base room.andE₁ (Common.one_le_mul _ _ hF hF) (boost L p hL)
    (zero_le _) level early columns hist size offset room.andE₂ (z.cleared_stage_loss p active places)

#print axioms marked_threshold

end TerminalOriginalPrimeExponent.SourceData
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
