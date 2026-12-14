import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.TaylorProduct
import IPRADerivations.Algebra.FiniteSeries.UnitSum

/-! # Substitution preserves products and powers

The order of the argument ensures that terms past the input cutoff
vanish at the chosen output precision. The unit needs no such bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_mul (q F R S d N Z A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMul q F R S (succ d) A B) ≐
      jetMul q F R S N (evalJet q F R S d N Z A) (evalJet q F R S d N Z B) :=
  (eval_jet_sequence (productBody jetEntry jetEntry) q F R S d N Z (productData q F R S A B)).eqTrans
    (taylor_product jetEntry jetEntry q F R S N d Z A B a hq hF hR low cut).eqSymm

theorem eval_jet_unit (q F R S d N Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetUnit q F R S (succ d)) ≐ jetUnit q F R S N := by
  refine (eval_jet_sequence constantBody q F R S d N Z (constantData q F (coeffUnit q F R S))).eqTrans ?_
  unfold taylorAt
  refine jet_sum_unit _ _ _ _ _ _ _ _ hq hF hR ?_ ?_
  · refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_act_congr _ _ _ _ _ (constant_zero _ _ _) (jet_power_zero _ _ _ _ _ _)).eqTrans
      (jet_act_unit_square _ _ _ _ _ hq hF hR)
  · ipra_enter [pos,_hi] using [subst_taylorData,subst_constantData,subst_coeffUnit]
    refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
    ipra_rw [Common.pos_of_one_le pos,constant_succ] using [subst_inst2]

theorem eval_jet_power (q F R S d N Z A i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetPower q F R S (succ d) A i) ≐
      jetPower q F R S N (evalJet q F R S d N Z A) i := by
  ipra_induct i using [subst_evalJet,subst_jetPower]
  · refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_power_zero _ _ _ _ _ _)).eqTrans ?_
    exact (eval_jet_unit _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR,low,cut] using [subst_evalJet,subst_jetPower,subst_jetVanish,pw]
    refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR low cut).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (jet_power_succ _ _ _ _ _ _ _).eqSymm

#print axioms eval_jet_mul
#print axioms eval_jet_unit
#print axioms eval_jet_power

end LeanProofs.IPRA.Algebra.FiniteSeries
