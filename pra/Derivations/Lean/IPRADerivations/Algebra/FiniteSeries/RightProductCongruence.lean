import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.Rectangle

/-! # Comparing series after multiplication by a fixed right factor

Two sums need only agree termwise after multiplication. When the
factor has zero constant coefficient, terms of order d can already
be discarded at precision d + 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_sum_mul_right_congr (f g : PTm 2) (q F R S N D t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift D) ≐
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 g (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetSum f q F N t x) D ≐
      jetMul q F R S N (jetSum g q F N t y) D := by
  ipra_induct_upto t using [subst_jetMul,subst_jetSum]
  · exact jet_mul_congr _ _ _ _ _ ((jet_sum_zero f _ _ _ _).eqTrans
      (jet_sum_zero g _ _ _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,hi] with [hq] using [subst_jetMul,subst_jetSum]
    refine (jet_mul_congr _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (jet_sum_succ g _ _ _ _ _) (.eqRefl _)).eqSymm
    refine (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_add_mul _ _ _ _ _ _ _ _ hq).eqSymm)
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

theorem jet_act_power_mul_out (q F R S d C Y j D : PTm n)
    (hY : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (hD : Γ ⊢[PRAAx] jetVanish q F (succ d) D one)
    (late : Γ ⊢[PRAAx] le d j) :
    let N := succ d
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N C (jetPower q F R S N Y j)) D ≐
      jetZero q F N := by
  refine jet_vanish_zero_mul _ _ _ _ _ _ _ _ _
    (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hY)) hD ?_
  exact le_congr (.eqRefl _) ((succ_eq_add_one _).eqTrans
    (congrAdd (one_mul _).eqSymm (.eqRefl _))) (Common.succ_le_succ late)

#print axioms jet_sum_mul_right_congr
#print axioms jet_act_power_mul_out

end LeanProofs.IPRA.Algebra.FiniteSeries
