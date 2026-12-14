import IPRADerivations.Algebra.DividedPowers.OrdinaryPower
import IPRADerivations.Algebra.DividedPowers.OrdinaryPrincipal
import IPRADerivations.Algebra.FiniteSeries.CoprimePower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfReduction

/-! # Recover a dilation of a principal unit from a coprime power

Raise the given dilation to an inverse exponent modulo the period.
At an odd prime the argument also applies to twice any exponent
prime to the residue characteristic. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (recoveryExponent cancel_two_mod)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
    {c : TableContext Γ} {p k T j δ : PTm n}

theorem IsDilation.of_coprime_pow (hd : IsDilation c p (jetPow c (ofJet c T) j))
    (unit : Principal c T) (hq : c.q = pw p k) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le IPRA.one k) (hN : Γ ⊢[PRAAx] le IPRA.one c.N)
    (hj : Γ ⊢[PRAAx] IPRA.neg (dvd p j)) :
    IsDilation c p (ofJet c T) := by
  have hR := c.hR
  have fixed := unit.fixed
  have init := unit.init
  rw [hq] at hR fixed init
  have recover := jet_coprime_root p k c.F c.R c.S c.N T j c.N hp hk c.hF hR hN
    (amplitude_absorb _) hj fixed init
  rw [← hq] at recover
  rw [← of_jet_congr c recover]
  exact hd.pow (recoveryExponent p k c.N j)

theorem IsDilation.of_doubled_pow (hd : IsDilation c p (jetPow c (ofJet c T) (two * δ)))
    (unit : Principal c T) (hq : c.q = pw p k) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le IPRA.one k) (hN : Γ ⊢[PRAAx] le IPRA.one c.N)
    (odd : Γ ⊢[PRAAx] rem p two ≐ IPRA.one) (hδ : Γ ⊢[PRAAx] IPRA.neg (dvd p δ)) :
    IsDilation c p (ofJet c T) := by
  refine hd.of_coprime_pow unit hq hp hk hN (.impI (hδ.wk.impE ?_))
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (cancel_two_mod p δ PTm.zero pos.wk odd.wk ?_).eqTrans (rem_zero _)
  exact Prf.hyp0.eqTrans ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)).eqSymm

#print axioms IsDilation.of_coprime_pow
#print axioms IsDilation.of_doubled_pow

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
