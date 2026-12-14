import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.ActionAdd

/-! # A sum with one surviving initial action after mapping coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_sum_first_act (f g : PTm 2) (Q D R S p I r s x N m y C A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (first : Γ ⊢[PRAAx] jetMap f N x (inst2 g zero y) ≐ jetAct p I r s N C A)
    (tail : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (succ (var 0)) (Syn.shift y)) ≐
        jetZero (Syn.shift p) (Syn.shift I) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N (succ m) y) ≐ jetAct p I r s N C A := by
  ipra_induct_upto m using [subst_jetMap,subst_jetSum,subst_jetAct]
  · refine (jet_map_congr f _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans ?_
    refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    refine (jet_add_congr _ _ _ ?_ first).eqTrans (jet_zero_add_act _ _ _ _ _ _ _ hp)
    exact (jet_map_congr f _ _ (jet_sum_zero g _ _ _ _)).eqTrans
      (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ hom)
  · ipra_step [ih,hi] with [hp,hom] using [subst_coeffHom,subst_jetMap,subst_jetSum,subst_jetAct]
    refine (jet_map_congr f _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans ?_
    refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (tail.allOpen.wk2.impE hi)).eqTrans ?_
    exact (jet_add_comm _ _ _ _ _).eqTrans (jet_zero_add_act _ _ _ _ _ _ _ hp)

#print axioms jet_map_sum_first_act

end LeanProofs.IPRA.Algebra.FiniteSeries
