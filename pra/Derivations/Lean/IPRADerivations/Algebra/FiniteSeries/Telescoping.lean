import IPRADerivations.Algebra.FiniteSeries.Extend

/-! # Telescoping finite series without subtracting coefficient tables -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If g(i) is f(i) plus g(i+1), then every partial sum plus its
unconsumed tail is the reduction of the starting value. -/
theorem jet_telescoping (f g : PTm 2) (q F N T x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetAdd q F N (jetSum f q F N T x) (inst2 g T y) ≐
      jetAdd q F N (jetZero q F N) (inst2 g zero y) := by
  ipra_induct_upto T using [subst_jetSum,subst_inst2,subst_jetAdd,subst_jetZero]
  · exact jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _) (.eqRefl _)
  · ipra_step [ih,hi] with [hq] using [subst_jetSum,subst_inst2,subst_jetAdd,subst_jetZero]
    refine (jet_add_congr _ _ _ (jet_sum_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_assoc _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ ih)
    exact jet_add_congr _ _ _ (.eqRefl _) (step.allOpen.wk2.impE hi).eqSymm

theorem jet_sum_of_tails (f g : PTm 2) (q F R S N T x y A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (start : Γ ⊢[PRAAx] inst2 g zero y ≐ jetMul q F R S N A B)
    (stop : Γ ⊢[PRAAx] inst2 g T y ≐ jetZero q F N)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetSum f q F N T x := by
  refine (jet_zero_add_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) start.eqSymm).eqTrans ?_
  refine (jet_telescoping _ _ _ _ _ _ _ _ hq step).eqSymm.eqTrans ?_
  exact (jet_add_congr _ _ _ (.eqRefl _) stop).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq)

#print axioms jet_telescoping
#print axioms jet_sum_of_tails

end LeanProofs.IPRA.Algebra.FiniteSeries
