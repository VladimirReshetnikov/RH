import IPRADerivations.Algebra.FiniteSeries.FrobeniusPower
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSum

/-! # Iterating Frobenius on a finite lacunary series -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A sum of terms fixed by the first power is itself fixed, including
the empty sum. No primality or modular coefficient law is required. -/
theorem jet_power_one_sum (f : PTm 2) (q F R S N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) one ≐ inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetSum f q F N t x) one ≐ jetSum f q F N t x := by
  ipra_induct_upto t using [subst_jetPower,subst_jetSum]
  · ipra_rw [jet_sum_zero] using [subst_jetPower]
    exact jet_zero_power _ _ _ _ _ one (le_refl _)
  · ipra_step [ih,hi] with [hq] using [subst_jetPower,subst_jetSum]
    ipra_rw [jet_sum_succ] using [subst_jetPower]
    exact (jet_power_one_add _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem lacunary_power_one (q F R S N A p k T j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (lacunary q F R S N A p k T j) one ≐
      lacunary q F R S N A p k T j := by
  unfold lacunary
  refine jet_power_one_sum _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_lacunaryData,subst_jetPower]
  ipra_rw [lacunary_at] using [subst_jetPower]
  exact (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.mul_one_right _))

variable [ModularCoefficients]

/-- Raising to p^e adds e to every exponent index without changing
the number of terms or the step between indices. -/
theorem lacunary_iterate (p F R S N A k T j e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (lacunary p F R S N A p k T j) (pw p e) ≐
      lacunary p F R S N A p k T (j+e) := by
  ipra_induct e using [subst_jetPower,subst_lacunary,pw]
  · ipra_rw [pw_zero,add_zero] using [subst_jetPower,subst_lacunary]
    exact lacunary_power_one _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR
  · ipra_step [ih] with [hp,hF,hR] using [subst_jetPower,subst_lacunary,subst_prime,pw]
    ipra_rw [pw_succ,add_succ] using [subst_jetPower,subst_lacunary]
    refine (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqSymm.eqTrans ?_
    exact (jet_power_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      (lacunary_frobenius _ _ _ _ _ _ _ _ _ hp hF hR)

#print axioms jet_power_one_sum
#print axioms lacunary_power_one
#print axioms lacunary_iterate

end LeanProofs.IPRA.Algebra.FiniteSeries
