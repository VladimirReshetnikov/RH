import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitProduct

/-! On the divisor set of a prime power only the indices one and p
contribute. The proof keeps a common Möbius cutoff covering p. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one)

theorem unit_mu (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] (muP (succ q) one ≐ one) ⋏ (muN (succ q) one ≐ zero) := by
  have b := MobiusBounds.mu_bound (Common.succ_pos zero) (Order.succ_le_succ hq)
  have r := (congrAp2 remF (Mobius.om_two_one (Γ := Γ)) (.eqRefl two)).eqTrans (rem_zero _)
  have s := (Common.congrEqb (Mobius.sq_two_one (Γ := Γ)) (.eqRefl zero)).eqTrans (eqb_of_eq (.eqRefl _))
  exact .andI (b.andE₁.eqTrans ((congrMul s ((Common.congrEqb r (.eqRefl _)).eqTrans
    (eqb_of_eq (.eqRefl _)))).eqTrans (one_mul _)))
    (b.andE₂.eqTrans (mul_eq_zero_of_right ((Common.congrEqb r (.eqRefl _)).eqTrans
      (eqb_of_ne Mobius.zero_ne_one'))))

theorem prime_mu (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] (muP (succ q) p ≐ zero) ⋏ (muN (succ q) p ≐ one) := by
  have b := unit_mu (le_trans (le_trans Common.one_le_two hp.andE₁) (Order.le_of_lt_succ h))
  have t := Mobius.swap hp h (Common.succ_pos zero) (val_one hp.andE₁)
  ipra_rw [one_mul] at t using [Mobius.muP,Mobius.muN,Mobius.sq,Mobius.om]
  exact .andI (t.andE₁.eqTrans b.andE₂) (t.andE₂.eqTrans b.andE₁)

theorem divisor_contains_prime (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (u : Γ ⊢[PRAAx] dvd d (pw p e))
    (ne : Γ ⊢[PRAAx] neg (d ≐ one)) : Γ ⊢[PRAAx] dvd p d := by
  ipra_rcases eq_or_ne (rem d p) zero as h | h with [hp,hd,u,ne]
  · exact h
  have a := gcd_comm_one hd (LeanProofs.IPRA.gcd_prime hp h)
  exact .botE _ (ne.impE (eq_one_of_coprime_dvd hd (Totient.coprime_pow hd a e) u))

theorem square_mu (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (u : Γ ⊢[PRAAx] dvd d (pw p e))
    (ne : Γ ⊢[PRAAx] neg (d ≐ one)) (np : Γ ⊢[PRAAx] neg (d ≐ p)) :
    Γ ⊢[PRAAx] (muP (succ q) d ≐ zero) ⋏ (muN (succ q) d ≐ zero) := by
  have b := eq_of_dvd' (Common.pos_of_two_le hp.andE₁) (divisor_contains_prime hp hd u ne)
  have ha := pos_of_eq_mul hd b
  have c := b.eqTrans (mul_comm _ _)
  have v := dvd_trans' ha hd (dvd_of_eq' ha c) u
  have r : Γ ⊢[PRAAx] neg (quo d p ≐ one) :=
    .impI (np.wk.impE (c.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _))))
  have w := divisor_contains_prime hp ha v r
  have t := Mobius.kill hp h ha (Common.one_le_of_pos (val_eq_succ_pred_of_dvd hp.andE₁ ha w))
  ipra_rw [c] using [Mobius.muP,Mobius.muN,Mobius.sq,Mobius.om]
  exact t

#print axioms unit_mu
#print axioms prime_mu
#print axioms square_mu

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
