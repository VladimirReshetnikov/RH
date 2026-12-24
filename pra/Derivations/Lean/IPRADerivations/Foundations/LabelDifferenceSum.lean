import IPRADerivations.Foundations.PeriodicSumLabel
import IPRADerivations.Foundations.SignedSums

/-! # Adding signed differences represented by natural labels

Represent each signed summand by a natural term after moving its
negative part to the other side of the label equality. Adding these
equalities requires only preservation of addition by the label map. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Foundations.SumLabelFold

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_difference_sum (V : PTm 2) (op : PTm 3) (f : ZB) (r : PTm 2) (N a b w : PTm n)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 V (f.val (var 0) (Syn.shift a)).pos (Syn.shift w) ≐
      inst2 V ((f.val (var 0) (Syn.shift a)).neg + inst2 r (var 0) (Syn.shift b)) (Syn.shift w))) :
    Γ ⊢[PRAAx] inst2 V (f.sum N a).pos w ≐
      inst2 V ((f.sum N a).neg + ap2 (sumF r) N b) w := by
  dsimp only [ZB.val,ZB.sum] at row ⊢
  ipra_induct_upto N using [subst_inst2,subst_ap2]
  · refine congrInst2 V ((sum_zero f.pos a).eqTrans ?_) (.eqRefl w)
    exact ((congrAdd (sum_zero f.neg a) (sum_zero r b)).eqTrans (zero_add zero)).eqSymm
  · ipra_step [ih,hi] with [law] using [subst_preservesAdd,subst_inst2,subst_ap2]
    refine (congrInst2 V (sum_succ' f.pos _ _) (.eqRefl _)).eqTrans ?_
    refine (map_add_congr V op _ law ih (row.allOpen.wk.wk.impE hi)).eqTrans ?_
    refine congrInst2 V (Prf.eqTrans ?_
      (congrAdd (sum_succ' f.neg _ _) (sum_succ' r _ _)).eqSymm) (.eqRefl _)
    simp only [Syn.shift]
    ipra_ring

#print axioms map_difference_sum

end LeanProofs.IPRA.Foundations.SumLabelFold
