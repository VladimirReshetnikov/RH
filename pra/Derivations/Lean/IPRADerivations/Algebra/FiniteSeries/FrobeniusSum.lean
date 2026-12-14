import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Algebra.FiniteSeries.Lacunary
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! Frobenius on a finite sum of jets. For a lacunary sum of powers,
raising the sum to p advances the initial index by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_zero_power (q F R S N k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetZero q F N) k ≐ jetZero q F N :=
  (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.pos_of_one_le hk)).eqTrans
    ((jet_power_succ _ _ _ _ _ _ _).eqTrans (jet_mul_zero _ _ _ _ _ _))

variable [ModularCoefficients]

theorem jet_frobenius_sum (f g : PTm 2) (p F R S N t x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift p) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetPower p F R S N (jetSum f p F N t x) p ≐ jetSum g p F N t y := by
  ipra_induct_upto t using [subst_jetPower,subst_jetSum]
  · refine (jet_power_congr _ _ _ _ _ (jet_sum_zero f p F N x) (.eqRefl p)).eqTrans ?_
    exact (jet_zero_power _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)).eqTrans
      (jet_sum_zero g p F N y).eqSymm
  · ipra_step [ih,hi] with [hp,hF,hR] using [subst_prime,subst_jetPower,subst_jetSum]
    refine (jet_power_congr _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (jet_frobenius_add _ _ _ _ _ _ _ hp hF hR).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem lacunary_frobenius (p F R S N A k T j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (lacunary p F R S N A p k T j) p ≐
      lacunary p F R S N A p k T (succ j) := by
  unfold lacunary
  refine jet_frobenius_sum _ _ _ _ _ _ _ _ _ _ hp hF hR ?_
  ipra_enter [_hi] with [hp,hF,hR] using [subst_prime,subst_lacunaryData,subst_jetPower]
  refine (jet_power_congr _ _ _ _ _ (lacunary_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine jet_power_congr _ _ _ _ _ (.eqRefl _) ((pw_succ _ _).eqSymm.eqTrans ?_)
  exact congrAp2 powF (succ_add _ _).eqSymm (.eqRefl _)

#print axioms jet_zero_power
#print axioms jet_frobenius_sum
#print axioms lacunary_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
