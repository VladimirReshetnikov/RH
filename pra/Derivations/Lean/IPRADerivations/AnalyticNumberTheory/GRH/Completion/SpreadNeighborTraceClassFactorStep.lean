import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFactorList

/-! One-step arithmetic for the compressed block list. Outside the
list both the degree and the ordinary prime power product stay put.
At a retained prime compare the new degree after multiplying by p. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

theorem skip_prime (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) :
    Γ ⊢[PRAAx] rank eB (succ p) q ≐ rank eB p q := by
  refine (rank_succ eB p q).eqTrans ?_
  ipra_rw [h,sg_zero,add_zero] using [sg]

theorem take_prime (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] rank eB (succ p) q ≐ succ (rank eB p q) := by
  refine (rank_succ eB p q).eqTrans ?_
  ipra_rw [divisor_one h,sg_succ zero] using [sg]
  ipra_ring

theorem skip_power (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) :
    Γ ⊢[PRAAx] pw p (isP p*val p q) ≐ one := by
  refine .orE (isP_01 p) (FactorVector.f_zero Prf.hyp0) ?_
  rw [inst2_e] at h
  have hz := h.wk (ψ := isP p ≐ one)
  have hi := (Prf.hyp0 : ((isP p ≐ one) :: Γ) ⊢[PRAAx] isP p ≐ one)
  have ht := Valuation.ne_of_eqb_zero ((one_mul _).eqSymm.eqTrans
    ((congrMul hi.eqSymm (.eqRefl _)).eqTrans hz))
  have t := ValuationMul.val_zero_of_not_dvd (prime_of_isP hi).andE₁ (Common.pos_of_one_le hq.wk) ht
  exact (FactorVector.f_one hi).eqTrans ((congrAp2 powF t (.eqRefl _)).eqTrans (pw_zero _))

theorem prime_at_rank (hp : Γ ⊢[PRAAx] lt p (succ q)) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] inst2 primeList (rank eB p q) q ≐ p := by
  rw [prime_read]
  exact sel_rank eB hp h

theorem take_power (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] pw p (isP p*val p q) ≐ pw p (pred (val p q))*p := by
  have d := divisor_data h
  have t := val_eq_succ_pred_of_dvd (prime_of_isP d.andE₁).andE₁ (Common.pos_of_one_le hq) d.andE₂
  exact (FactorVector.f_one d.andE₁).eqTrans ((congrAp2 powF t (.eqRefl _)).eqTrans (pw_succ _ _))

theorem degree_ratio (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] degree primeList powerList (rank eB (succ p) q) q * pw p (inst2 eB p q) ≐
      degree primeList powerList (rank eB p q) q * pw p (isP p*val p q) * pw (monus p one) (inst2 eB p q) := by
  ipra_rcases eq_or_ne (inst2 eB p q) zero as h | h with [hq,hp]
  · ipra_rw [skip_prime h,skip_power hq h,h,pw_zero,pw_zero] using [subst_degree]
    ipra_ring
  · have h1 := Common.pos_of_two_le (prime_of_isP (divisor_data h).andE₁).andE₁
    have e := (congrMonus h1 (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
    ipra_rw [take_prime h,degree_step,divisor_one h,Common.pw_one,Common.pw_one,e,take_power hq h] using [subst_degree]
    rw [power_read]
    ipra_rw [prime_at_rank hp h] using [subst_val]
    ipra_ring

#print axioms degree_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
