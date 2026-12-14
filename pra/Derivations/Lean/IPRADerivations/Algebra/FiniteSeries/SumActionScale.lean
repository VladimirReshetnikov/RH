import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Compare two finite sums after coefficient and scalar actions -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_add_series (q F N a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAdd q F N A B) ≐
      jetAdd q F N (jetScale q F N a A) (jetScale q F N a B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScale,subst_jetAdd]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  exact sum_congr _ _ (jet_scale_at _ _ _ _ _ _ hi).eqSymm (jet_scale_at _ _ _ _ _ _ hi).eqSymm

theorem jet_sum_act_scale (f g : PTm 2) (q F R S N C a t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift C) (inst2 f (var 0) (Syn.shift x)) ≐
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (Syn.shift a) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetAct q F R S N C (jetSum f q F N t x) ≐
      jetScale q F N a (jetSum g q F N t y) := by
  ipra_induct_upto t using [subst_jetAct,subst_jetSum,subst_jetScale]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g] using [subst_jetAct,subst_jetScale]
    exact (jet_act_zero_series _ _ _ _ _ _ hq).eqTrans (jet_scale_zero_series _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_jetAct,subst_jetSum,subst_jetScale]
    ipra_rw [jet_sum_succ f,jet_sum_succ g,jet_act_add _ _ _ _ _ _ _ _ hq,
      jet_scale_add_series _ _ _ _ _ _ hq] using [subst_jetAct,subst_jetScale]
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

#print axioms jet_scale_add_series
#print axioms jet_sum_act_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
