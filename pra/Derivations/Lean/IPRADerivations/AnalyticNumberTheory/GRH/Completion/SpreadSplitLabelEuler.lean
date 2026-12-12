import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRatio

/-! The number k of distinct prime divisors gives
2^k ≤ rad N and N ≤ (k+1) φ(N). Only the running
products and their Euler identity are used. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors

open_ipra exports
open EulerProduct (eB pB F₁ F₂ inst2_e inst2_pB inst2_F₁ inst2_F₂ PP euler_product_at)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (N : PTm n) := ap2 (sumF eB) (succ N) N

ipra_subst count [subst_ap2]

theorem step (i N k U V : PTm n) (h : Γ ⊢[PRAAx] bounds i k U V) :
    Γ ⊢[PRAAx] bounds (succ i) (k+inst2 eB i N)
      (U*inst2 (EulerProduct.pB F₁) i N) (V*inst2 (EulerProduct.pB F₂) i N) := by
  rw [EulerProduct.inst2_pB,EulerProduct.inst2_pB,inst2_F₁,inst2_F₂]
  ipra_cases (alternatives i N) as [z,b] with [h]
  · ipra_rw [z,add_zero,pw_zero,pw_zero,Common.mul_one_right,Common.mul_one_right] using [subst_bounds]
    exact skip _ _ _ _ h
  · ipra_rw [b.andE₁,pw_one,pw_one,← succ_eq_add_one] using [subst_bounds]
    exact include_prime _ _ _ _ h b.andE₂

theorem running (N i : PTm n) :
    Γ ⊢[PRAAx] bounds i (ap2 (sumF eB) i N)
      (ap2 (prodF (EulerProduct.pB F₁)) i N) (ap2 (prodF (EulerProduct.pB F₂)) i N) := by
  ipra_induct i using [subst_bounds,subst_ap2]
  · ipra_rw [sum_zero,prod_zero,prod_zero] using [subst_bounds]
    exact .andI (.orI₁ (.eqRefl _)) (.andI (le_congr (pw_zero _).eqSymm (.eqRefl _) (le_refl _))
      (by ipra_le!))
  · ipra_step [ih] using [subst_bounds,subst_ap2]
    ipra_rw [sum_succ,prod_succ,prod_succ] using [subst_bounds]
    exact step _ _ _ _ _ ih

theorem estimate (N : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw two (count N)) N ⋏ le N ((count N+one)*phi N) := by
  have h := (running (Γ := Γ) N (succ N)).andE₂
  have pos := le_trans (pw_one_le Common.one_le_two _) h.andE₁
  have bound := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le'
    (Common.pos_of_one_le pos) (Radical.rad_dvd N) (Common.pos_of_one_le hn)
  refine .andI (le_trans h.andE₁ bound) (Common.mul_cancel_le pos ?_)
  have e : Γ ⊢[PRAAx] phi N*PP F₁ N ≐ N*PP F₂ N := euler_product_at N
  have ratio : Γ ⊢[PRAAx] le (PP F₁ N) ((count N+one)*PP F₂ N) := h.andE₂
  ipra_le 𝔞 N*sl ratio with
    (𝔞 (count N)+1)*natEq e

#print axioms running
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors
