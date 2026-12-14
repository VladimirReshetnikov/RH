import IPRADerivations.Algebra.FiniteSeries.WeightedSum
import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! Natural weights preserve a common support restriction and a common
lower bound on the order of vanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_sum_support (f g : PTm 2) (x q F N m W y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport f (Syn.shift x) (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSupport f x q F N (weightedSum g q F N m W y) := by
  unfold weightedSum
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_weightedData]
  ipra_rw [weighted_at] using [subst_jetSupport]
  exact jet_support_scale _ _ _ _ _ _ _ (rows.allOpen.wk.impE hi)

theorem weighted_sum_vanish (f : PTm 2) (q F N m W x a : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift a))) :
    Γ ⊢[PRAAx] jetVanish q F N (weightedSum f q F N m W x) a := by
  unfold weightedSum
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_weightedData]
  ipra_rw [weighted_at] using [subst_jetVanish]
  exact jet_vanish_scale _ _ _ _ _ _ (rows.allOpen.wk.impE hi)

theorem weighted_sum_normalized (f : PTm 2) (q F N m W x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (weightedSum f q F N m W x) ≐
      weightedSum f q F N m W x :=
  (jet_add_comm _ _ _ _ _).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq)

#print axioms weighted_sum_support
#print axioms weighted_sum_vanish
#print axioms weighted_sum_normalized

end LeanProofs.IPRA.Algebra.FiniteSeries
