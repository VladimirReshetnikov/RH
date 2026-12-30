import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSingleAllocation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius

/-! # A single weighted entry from a power of a prime

On the primes below the cutoff, the valuation row of a prime
power is supported at one index. The same calculation applies
after taking an additional power. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open Mobius (val_pp)
open Primes (prime)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (value nonzero value_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {Γ : List (Fm PTm 1)} {q p : PTm 1}

def primePower (q n : PTm 1) := scalarPower (natCode q) n

theorem prime_power_nonzero (n : PTm 1) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] nonzero (primePower q n) :=
  (value_power q (natCode q) n hq
    (value_natCode q q hq (le_trans Common.one_le_two (Mobius.prime_two hq))).andE₁).andE₁

theorem single_entry_at (q n p : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq ((singleEntry q (ZT.ofNat n)).val p (var 0))
      (ZT.ofNat (eqb p q*n)) := by
  let b := eqb (var 0 : PTm 2) (Syn.shift q)
  have read (a : PTm 1) : inst2 (b*Syn.shift a) p (var 0) = eqb p q*a := by
    simp only [b,inst2,PTm.subst_mul,eqb,PTm.subst_monus,PTm.subst_add,one,
      PTm.subst_succ,PTm.subst_zero,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero]
  change Γ ⊢[PRAAx] ZT.eq ⟨inst2 (b*Syn.shift n) p (var 0),inst2 (b*Syn.shift zero) p (var 0)⟩ _
  rw [read,read]
  exact congrAdd (.eqRefl (eqb p q*n)) (mul_zero (eqb p q)).eqSymm

theorem prime_power_entry (n P : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] ZT.eq (value p (scalarPower (primePower q n) P))
      (ZT.ofNat P*(singleEntry q (ZT.ofNat n)).val p (var 0)) := by
  have h := value_natCode p q hp (le_trans Common.one_le_two (Mobius.prime_two hq))
  have b := value_power p (natCode q) n hp h.andE₁
  have a := value_power p (primePower q n) P hp b.andE₁
  ipra_lc [primePower] ZT.toZ_eq a.andE₂ + 𝔞 P*ZT.toZ_eq b.andE₂ +
    𝔞 (P*n)*(ZT.toZ_eq h.andE₂ + natEq (val_pp hp hq)) -
    𝔞 P*ZT.toZ_eq (single_entry_at (Γ := Γ) q n p)

#print axioms prime_power_nonzero
#print axioms single_entry_at
#print axioms prime_power_entry

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
