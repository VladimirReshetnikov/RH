import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.Foundations.SignedWeightedNatural
import IPRADerivations.Core.IntegerEquality

/-! # Pricing a difference of two natural rows

When each prime entry is a fixed multiple of the first row minus
the second row, its logarithmic total can be read as a difference
of natural sums. Nonprime entries are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra


open LeanProofs.IPRA.Foundations.SignedWeightedNatural (natural_weight signed_nat_val)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalCorrectedGain (aggregate net net_at)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} (A : ZB) (M L N : PTm 1)

theorem same_on_primes (B : ZB)
    (read : ∀ {Δ : List (Fm PTm 2)}, (Δ ⊢[PRAAx] prime (var 0)) →
      (Δ ⊢[PRAAx] ZT.eq (A.val (var 0) (var 1)) (B.val (var 0) (var 1)))) :
    Γ ⊢[PRAAx] ZT.eq ((weighted A (column M L)).sum N (var 0))
      ((weighted B (column M L)).sum N (var 0)) := by
  apply IntOrder.zle_antisym
  · apply weighted_column_le
    unfold primeMajorant
    ipra_enter [_hi,hp]
    ipra_zle 0 with -ZT.toZ_eq (read hp)
  · apply weighted_column_le
    unfold primeMajorant
    ipra_enter [_hi,hp]
    ipra_zle 0 with ZT.toZ_eq (read hp)

theorem linear_prime_total (u : PTm 1) (f g : PTm 2)
    (read : ∀ {Δ : List (Fm PTm 2)}, (Δ ⊢[PRAAx] prime (var 0)) →
      (Δ ⊢[PRAAx] ZT.eq (A.val (var 0) (var 1))
        (ZT.ofNat (scalarAt u (var 1))*ZT.ofNat (inst2 f (var 0) (var 1)) -
          ZT.ofNat (inst2 g (var 0) (var 1))))) :
    let w := column M L
    Γ ⊢[PRAAx] ZT.eq ((weighted A w).sum N (var 0))
      (ZT.ofNat (u*ap2 (sumF (f*w)) N (var 0)) - ZT.ofNat (ap2 (sumF (g*w)) N (var 0))) := by
  intro w
  let B := net (ZB.ofNat f) (ZB.ofNat g) u
  have h := same_on_primes (Γ := Γ) A M L N B (by
    intro Δ hp
    have e := net_at (Γ := Δ) (ZB.ofNat f) (ZB.ofNat g) u (var 0) (var 1)
    rw [signed_nat_val,signed_nat_val] at e
    exact ZT.eq_trans (read hp) (ZT.eq_symm e))
  have total := ZT.eq_trans h (aggregate (ZB.ofNat f) (ZB.ofNat g) u w N (var 0))
  rw [at_variable] at total
  apply ZT.derive
  rw [ZT.toZ_eq total,ZT.toZ_sub,ZT.toZ_mul,natural_weight,natural_weight]
  simp only [ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,map_mul]

#print axioms same_on_primes
#print axioms linear_prime_total

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
