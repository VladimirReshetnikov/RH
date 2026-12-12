import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFactorStep

/-! The running degree times the product of the selected primes is
the ordinary factor reconstruction times the product of p−1. At the
end of the sieve the cleared Euler product identifies it with φ(q),
also when q = 1 and the list of prime blocks is empty. -/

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

def factors (F : PTm 2) (k q : PTm n) := ap2 (prodF (EulerProduct.pB F)) k q

ipra_subst factors

theorem factors_step (F : PTm 2) (p q : PTm n) :
    Γ ⊢[PRAAx] factors F (succ p) q ≐ factors F p q * pw (inst2 F p q) (inst2 eB p q) := by
  rw [← EulerProduct.inst2_pB]
  exact prod_succ _ _ _

theorem factors_positive (k q : PTm n) : Γ ⊢[PRAAx] le one (factors F₁ k q) := by
  ipra_binduct_upto k using [subst_factors]
  · exact le_congr (.eqRefl _) (prod_zero _ _).eqSymm (le_refl _)
  · ipra_step [ih,ht] using [subst_factors]
    ipra_rw [factors_step]
    rw [inst2_F₁]
    refine Common.one_le_mul _ _ ih ?_
    ipra_rcases eq_or_ne (inst2 eB (var 0) (Syn.shift q)) zero as h | h
    · ipra_rw [h,pw_zero]
      exact le_refl _
    exact pw_one_le (le_trans Common.one_le_two (prime_of_isP (divisor_data h).andE₁).andE₁) _

private theorem extend {a b c d t u y w : PTm n}
    (h : Γ ⊢[PRAAx] a*b ≐ c*d) (e : Γ ⊢[PRAAx] t*u ≐ a*y*w) :
    Γ ⊢[PRAAx] t*(b*u) ≐ c*y*(d*w) := by
  ipra_lc 𝔞 b*natEq e + 𝔞 (y*w)*natEq h

theorem degree_prefix (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (succ q)) :
    Γ ⊢[PRAAx] degree primeList powerList (rank eB k q) q * factors F₁ k q ≐
      R k q * factors F₂ k q := by
  ipra_binduct_upto k using [subst_degree,rank,subst_R,subst_factors]
  · ipra_rw [rank_zero] using [subst_degree]
    exact congrMul ((prod_zero _ _).eqTrans (prod_zero _ _).eqSymm)
      ((prod_zero _ _).eqTrans (prod_zero _ _).eqSymm)
  · ipra_step [ih,ht] with [hq,hk] using [subst_degree,rank,subst_R,subst_factors]
    have e := degree_ratio hq (lt_of_lt_of_le ht hk)
    ipra_rw [factors_step F₁,factors_step F₂,R_succ]
    rw [inst2_F₁,inst2_F₂]
    exact extend ih e

theorem degree_phi (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] degree primeList powerList (factorCount q) q ≐ phi q := by
  have recov := FactorVector.reconstruct (Common.pos_of_one_le hq) (Order.lt_succ_of_le (le_refl q))
  have e := (degree_prefix hq (le_refl _)).eqTrans ((congrMul recov (.eqRefl _)).eqTrans
    (EulerProduct.euler_product_at q).eqSymm)
  exact Common.mul_cancel_eq (Common.pos_of_one_le (factors_positive _ _))
    ((mul_comm _ _).eqTrans (e.eqTrans (mul_comm _ _)))

theorem diagonal_phi (i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] ramanujan primeList powerList (factorCount q) q i i ≐ signed (phi q) zero :=
  (diagonal_value _ _ _ _ _ (prime_floor q)).eqTrans (signed_congr_parts (degree_phi hq) (.eqRefl _))

#print axioms degree_phi
#print axioms diagonal_phi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
