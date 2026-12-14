import IPRADerivations.Algebra.FiniteSeries.Lacunary

/-! Orders of vanishing of finite sums. A lacunary sum starting at
exponent p^j inherits the order of at least the first power. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_vanish_weaken (q F N A a b : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A b)
    (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] jetVanish q F N A a := by
  unfold jetVanish
  ipra_enter [hi,hd] with [hA,hab] using [subst_jetVanish]
  exact jet_vanish_at _ _ _ _ _ _ hA hi (lt_of_lt_of_le hd hab)

theorem jet_vanish_add (q F N A B a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetAdd q F N A B) a := by
  unfold jetVanish
  ipra_enter [hi,hd] with [hA,hB] using [subst_jetVanish,subst_jetAdd]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (jet_vanish_at _ _ _ _ _ _ hA hi hd)
    (jet_vanish_at _ _ _ _ _ _ hB hi hd)).eqTrans (empty_add_empty _ _)

theorem jet_vanish_sum (f : PTm 2) (q F N m x a : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift a))) :
    Γ ⊢[PRAAx] jetVanish q F N (jetSum f q F N m x) a := by
  ipra_binduct_upto m using [subst_jetVanish,subst_jetSum]
  · ipra_rw [jet_sum_zero] using [subst_jetVanish]
    unfold jetVanish
    ipra_enter [hi,_hd] using [subst_jetZero]
    exact jet_zero_at _ _ _ _ hi
  · ipra_step [ih,hi] using [subst_jetVanish,subst_jetSum]
    ipra_rw [jet_sum_succ] using [subst_jetVanish]
    exact jet_vanish_add _ _ _ _ _ _ ih (rows.allOpen.wk2.impE hi)

theorem lacunary_vanish_power (q F R S N A p k T j a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (lacunary q F R S N A p k T j) (a*pw p j) := by
  unfold lacunary
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp,hA] using [subst_jetVanish,subst_lacunaryData]
  ipra_rw [lacunary_at] using [subst_jetVanish]
  exact jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA)
    (mul_le_mul_left _ (pw_le_pw_exp hp (le_add_right _ _)))

theorem lacunary_vanish (q F R S N A p k T j a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (lacunary q F R S N A p k T j) a :=
  jet_vanish_weaken _ _ _ _ _ _ (lacunary_vanish_power q F R S N A p k T j a hp hA)
    (le_congr (Common.mul_one_right a) (.eqRefl _) (mul_le_mul_left a (pw_one_le hp j)))

#print axioms jet_vanish_weaken
#print axioms jet_vanish_add
#print axioms jet_vanish_sum
#print axioms lacunary_vanish_power
#print axioms lacunary_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
