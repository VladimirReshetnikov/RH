import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDifference

/-! # Transfer with a bound on the denominator primes

Only the support of the denominator matters outside the finite table.
The valuation of the assembled multiplier there can be zero or positive.
-/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open Products (fact)
open RationalPrimeValuation (value nonnegativeTail)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open GRH.TerminalGainWeight (column upperBounds)

theorem difference_of_tail {n : ℕ} {Δ : List (Fm PTm n)} {N x q S : PTm n} {A B : ZB}
    (tail : Δ ⊢[PRAAx] nonnegativeTail q N)
    (h : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      zle (A.val (var 0) (Syn.shift x))
        (B.val (var 0) (Syn.shift x)+ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))) :
    Δ ⊢[PRAAx] upperBounds (B + -A) N x q S one := by
  unfold GRH.TerminalGainWeight.upperBounds
  ipra_enter [hp]
  ipra_split
  · ipra_enter [hi] with [hp]
    have a := (h.allOpen.wk.wk.impE hi).impE hp
    ipra_zle [one,Syn.shift] zsl a with ZT.toZ_eq (difference_at A B (var 0) (Syn.shift x))
  exact tail.allOpen.wk.impE hp

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {q M L E : PTm 1} {a ζ H : ZT 1}

theorem transfer_tail (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (tail : Γ ⊢[PRAAx] nonnegativeTail q s.N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
      zle (A.val (var 0) (var 1))
        (B.val (var 0) (var 1)+ZT.ofNat (Syn.shift s.c)*value (var 0) (Syn.shift q))))
    (pay : Γ ⊢[PRAAx] allowance s (B + -A) one M E)
    (price : Γ ⊢[PRAAx] bound s (a+ζ) B H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat E) :=
  transfer hw hf hd hm hl arch (difference_of_tail tail h) pay (difference_combine A B s.N) price

#print axioms difference_of_tail
#print axioms transfer_tail

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
