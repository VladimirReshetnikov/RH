import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTransfer

/-! # Transfer on the volume chart with control of the denominator primes -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Products (fact)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonnegativeTail)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (allowance bound transfer_tail)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (localBounds)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open private mesh_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTransfer

variable {Γ : List (Fm PTm 1)}
  (s : Inputs) (x t B p I r : PTm 1) (z : Chart) (E v : PTm 1)
  {W : ZB} {q : PTm 1} {a ζ H : ZT 1}

theorem scheduled_tail (hd : Γ ⊢[PRAAx] le one (denominator s x t B)) :
    let o := data s x t B p
    let K := denominator s x t B
    let c := schedule s x t B p I r z
    let P := scale o z K E c.mesh c.horizon
    let T := fact o.far*E*fact c.horizon
    (Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) →
    (Γ ⊢[PRAAx] nonnegativeTail q (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] allowance P (W + -volumeRow z) one c.mesh (T*v)) →
    (Γ ⊢[PRAAx] bound P (a+ζ) W H) →
    (Γ ⊢[PRAAx] bound P a (volumeRow z) (H+ZT.ofNat (T*v))) := by
  intro o K c P T real tail h pay price
  have m := mesh_bounds s x t B p I r z hd
  exact transfer_tail (s := P) (M := c.mesh) (L := c.horizon)
    rfl rfl hd m.andE₁ m.andE₂.andE₁ real tail h pay price

#print axioms scheduled_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
