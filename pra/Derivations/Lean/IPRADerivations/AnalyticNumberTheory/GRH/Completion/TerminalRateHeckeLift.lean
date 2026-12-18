import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeVolume

/-! # One lift from the comparison and the inverse Hecke value

The comparison occurs once, the inverse value v times. The unused
allowance of the inverse value pays for the comparison mesh and,
if needed, for a common multiplier in the product formula. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_refl)
open Products (fact)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (Scale allowance bound combine mono of_primes product transfer_combined)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainWeight (column upperBounds)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L : PTm 1} {a c d : ZT 1} {A C R : ZB}

theorem lift_of_heights (hw : s.w = column M L) (T f m b N r k β Δ v η ε : PTm 1)
    (cmp : Γ ⊢[PRAAx] bound s a A (ZT.ofNat (v*(num 3*arch T f m b+r*β)+ε)))
    (inv : Γ ⊢[PRAAx] bound s c C (inversePrice m N T k β Δ-ZT.ofNat η))
    (room : Γ ⊢[PRAAx] le ε (v*η))
    (real : Γ ⊢[PRAAx] zle d (a+ZT.ofNat v*c))
    (finite : Γ ⊢[PRAAx] primeMajorant R (combine A C v) s.N) :
    Γ ⊢[PRAAx] bound s d R (ZT.ofNat v*lift T f m b N r k β Δ) := by
  apply of_primes hw (product v cmp inv) real finite
  unfold inversePrice lift
  ipra_zle sl room

theorem lift_of_transfer {q t E : PTm 1} {ζ : ZT 1} {B : ZB}
    (hw : s.w = column M L) (hf : s.F = fact L)
    (T f m b N r k β Δ v η ε : PTm 1)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (places : Γ ⊢[PRAAx] upperBounds B s.N (var 0) q s.c t)
    (pay : Γ ⊢[PRAAx] allowance s B t M E)
    (cmp : Γ ⊢[PRAAx] bound s a A (ZT.ofNat (v*(num 3*arch T f m b+r*β)+ε)))
    (inv : Γ ⊢[PRAAx] bound s c C (inversePrice m N T k β Δ-ZT.ofNat η))
    (room : Γ ⊢[PRAAx] le (ε+E) (v*η))
    (real : Γ ⊢[PRAAx] zle (d+ζ) (a+ZT.ofNat v*c))
    (finite : Γ ⊢[PRAAx] primeMajorant (combine R B t) (combine A C v) s.N) :
    Γ ⊢[PRAAx] bound s d R (ZT.ofNat v*lift T f m b N r k β Δ) := by
  have paid := product v cmp inv
  have before := of_primes hw paid real finite (zle_refl _)
  have after := transfer_combined hw hf hd hm hl scalar places pay before
  apply mono after (zle_refl _) (zle_refl _)
  unfold inversePrice lift
  ipra_zle sl room

#print axioms lift_of_heights
#print axioms lift_of_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
