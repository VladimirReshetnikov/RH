import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFactorStep

/-! The period computed in the frame recursion is the original conductor.
Comparing each prefix with the uncompressed prime-power product makes
the statement independent of any supplied factorization. -/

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

def factorScan (k q : PTm n) :=
  scan (baseInput primeList) (scaleInput primeList powerList) k q

ipra_subst factorScan [subst_scan]

theorem period_step (k q : PTm n) (hp : Γ ⊢[PRAAx] le two (inst2 primeList k q)) :
    Γ ⊢[PRAAx] period (factorScan (succ k) q) ≐
      period (factorScan k q) * (pw (inst2 primeList k q) (inst2 powerList k q) * inst2 primeList k q) := by
  have h := Common.pos_of_two_le hp
  have u : inst2 (baseInput primeList) k q = pred (inst2 primeList k q) := by simp [baseInput,inst2]
  have v : inst2 (scaleInput primeList powerList) k q = pred (pw (inst2 primeList k q) (inst2 powerList k q)) := by
    simp [scaleInput,inst2,pw]
  unfold factorScan
  ipra_rw [scan_step] using [subst_period]
  rw [u,v]
  exact (period_at _ _ _ _).eqTrans (congrMul (.eqRefl _)
    (congrMul (Common.pos_pw h _).eqSymm h.eqSymm))

theorem period_prefix (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (succ q)) :
    Γ ⊢[PRAAx] period (factorScan (rank eB k q) q) ≐ R k q := by
  ipra_binduct_upto k using [subst_period,subst_factorScan,rank,subst_R]
  · ipra_rw [rank_zero] using [subst_period,subst_factorScan]
    unfold factorScan
    ipra_rw [scan_zero] using [subst_period]
    exact (period_at _ _ _ _).eqTrans (prod_zero _ _).eqSymm
  · ipra_step [ih,ht] with [hq,hk] using [subst_period,subst_factorScan,rank,subst_R]
    have hp := lt_of_lt_of_le ht hk
    ipra_rcases eq_or_ne (inst2 eB (var 0) (Syn.shift q)) zero as h | h with [hp,hq,ih]
    · ipra_rw [skip_prime h,R_succ,skip_power hq h,Common.mul_one_right] using [subst_period,subst_factorScan]
      exact ih
    have h₂ := prime_at_rank hp h
    have h₁ := (prime_of_isP (divisor_data h).andE₁).andE₁
    ipra_rw [take_prime h,period_step _ _ (le_congr (.eqRefl _) h₂.eqSymm h₁),R_succ,take_power hq h]
      using [subst_period,subst_factorScan]
    rw [power_read]
    ipra_rw [ih,h₂] using [subst_val]

theorem factor_period (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] period (factorScan (factorCount q) q) ≐ q :=
  (period_prefix hq (le_refl _)).eqTrans
    (FactorVector.reconstruct (Common.pos_of_one_le hq) (Order.lt_succ_of_le (le_refl q)))

#print axioms factor_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
