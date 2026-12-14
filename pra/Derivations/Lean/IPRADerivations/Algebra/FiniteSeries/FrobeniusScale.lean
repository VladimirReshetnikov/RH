import IPRADerivations.Algebra.FiniteSeries.FrobeniusPower
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSum

/-! Iterated Frobenius commutes with natural scalar multiplication.
Multiplication by one can normalize the input, but this does not affect
any power. This also handles the zeroth Frobenius iterate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_one_power (q F R S N A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetPower q F R S N A k) ≐ jetPower q F R S N A k := by
  have fix := jet_power_unit q F R S N A k hq hF hR
  refine (jet_scale_congr _ _ _ (.eqRefl _) fix.eqSymm).eqTrans ?_
  refine (jet_scale_mul _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (jet_unit_one _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans fix

theorem jet_power_scale_one (q F R S N A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetScale q F N one A) k ≐ jetPower q F R S N A k := by
  ipra_induct k using [subst_jetPower,subst_jetScale]
  · exact (jet_power_zero _ _ _ _ _ _).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetScale]
    have pos := le_trans Common.one_le_two hq
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ((jet_scale_mul _ _ _ _ _ _ _ _ pos).eqTrans ?_)
    refine Prf.eqTrans ?_ (jet_scale_one_power _ _ _ _ _ _ _ hq hF hR)
    exact jet_scale_congr _ _ _ (.eqRefl _) ((jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans
      (jet_power_succ _ _ _ _ _ _ _).eqSymm)

theorem jet_scale_succ (p F N m A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetScale p F N (succ m) A ≐ jetAdd p F N (jetScale p F N m A) (jetScale p F N one A) :=
  (jet_scale_congr _ _ _ (succ_eq_add_one m) (.eqRefl _)).eqTrans (jet_scale_add _ _ _ _ _ _ hp)

variable [ModularCoefficients]

theorem jet_scale_zero (p F N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetScale p F N zero A ≐ jetZero p F N :=
  jet_scale_dvd _ _ _ _ _ hp (rem_zero _)

theorem jet_frobenius_scale (p F R S N m A e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (jetScale p F N m A) (pw p e) ≐
      jetScale p F N m (jetPower p F R S N A (pw p e)) := by
  ipra_induct m using [subst_jetPower,subst_jetScale,pw]
  · have pos := le_trans Common.one_le_two hp.andE₁
    refine (jet_power_congr _ _ _ _ _ (jet_scale_zero _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    exact (jet_zero_power _ _ _ _ _ _ (pw_one_le pos e)).eqTrans (jet_scale_zero _ _ _ _ pos).eqSymm
  · ipra_step [ih] with [hp,hF,hR] using [subst_jetPower,subst_jetScale,subst_prime,pw]
    have pos := le_trans Common.one_le_two hp.andE₁
    refine (jet_power_congr _ _ _ _ _ (jet_scale_succ _ _ _ _ _ pos) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (jet_scale_succ _ _ _ _ _ pos).eqSymm)
    refine (jet_frobenius_iterate _ _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
    exact jet_add_congr _ _ _ ih ((jet_power_scale_one _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans
      (jet_scale_one_power _ _ _ _ _ _ _ hp.andE₁ hF hR).eqSymm)

#print axioms jet_scale_one_power
#print axioms jet_power_scale_one
#print axioms jet_scale_succ
#print axioms jet_scale_zero
#print axioms jet_frobenius_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
