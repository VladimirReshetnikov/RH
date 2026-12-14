import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # Iterated Frobenius on truncated series

Taking a first power need not preserve an arbitrary table code.
It distributes across addition, and fixes every sum of powers exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_power_one_add (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAdd q F N A B) one ≐
      jetAdd q F N (jetPower q F R S N A one) (jetPower q F R S N B one) := by
  have first (X : PTm n) :
      Γ ⊢[PRAAx] jetPower q F R S N X one ≐ jetMul q F R S N (jetUnit q F R S N) X :=
    (jet_power_succ _ _ _ _ _ _ zero).eqTrans (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (.eqRefl _))
  exact (first _).eqTrans ((jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans
    (jet_add_congr _ _ _ (first A).eqSymm (first B).eqSymm))

theorem jet_power_one_of_sum (p F R S N Y A B a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (h : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A a) (jetPower p F R S N B b)) :
    Γ ⊢[PRAAx] jetPower p F R S N Y one ≐ Y := by
  refine (jet_power_congr _ _ _ _ _ h (.eqRefl _)).eqTrans (Prf.eqTrans ?_ h.eqSymm)
  refine (jet_power_one_add _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)).eqTrans ?_
  have fixed (X k : PTm n) :
      Γ ⊢[PRAAx] jetPower p F R S N (jetPower p F R S N X k) one ≐ jetPower p F R S N X k :=
    (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans
      (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.mul_one_right _))
  exact jet_add_congr _ _ _ (fixed A a) (fixed B b)

variable [ModularCoefficients]

theorem jet_frobenius_iterate (p F R S N A B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (jetAdd p F N A B) (pw p e) ≐
      jetAdd p F N (jetPower p F R S N A (pw p e)) (jetPower p F R S N B (pw p e)) := by
  ipra_induct e using [subst_jetPower,subst_jetAdd,pw]
  · ipra_rw [pw_zero] using [subst_jetPower,subst_jetAdd]
    exact jet_power_one_add _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
  · ipra_step [ih] with [hp,hF,hR] using [subst_jetPower,subst_jetAdd,subst_prime,pw]
    ipra_rw [pw_succ] using [subst_jetPower,subst_jetAdd]
    refine (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqSymm.eqTrans ?_
    refine (jet_power_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    exact (jet_frobenius_add _ _ _ _ _ _ _ hp hF hR).eqTrans (jet_add_congr _ _ _
      (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR) (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR))

#print axioms jet_power_one_add
#print axioms jet_power_one_of_sum
#print axioms jet_frobenius_iterate

end LeanProofs.IPRA.Algebra.FiniteSeries
