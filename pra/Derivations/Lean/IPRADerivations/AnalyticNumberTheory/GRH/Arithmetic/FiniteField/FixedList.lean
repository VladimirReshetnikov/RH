import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.RootIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Constants

/-! Append a proposed fixed point to the p−1 nonzero constants.
Index all p entries by the (p−1)-st root index. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra (p x i : PTm n) :=
  eqb i (pred p)*x + monus one (eqb i (pred p))*succ i

def fixedList : PTm 2 :=
  let z := var 1
  let p := fstT z
  rootIndex p (fstT (sndT z)) (fstT (sndT (sndT z))) (pred p)
    (extra p (sndT (sndT (sndT z))) (var 0))

ipra_subst extra

theorem fixed_list_at (p d H x i : PTm n) :
    Γ ⊢[PRAAx] inst2 fixedList i (args p d H x) ≐ rootIndex p d H (pred p) (extra p x i) := by
  unfold args
  ipra_eval [fixedList,subst_rootIndex,subst_extra]

variable {p d H x i : PTm n}

theorem extra_early (x : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred p)) :
    Γ ⊢[PRAAx] extra p x i ≐ succ i := by
  unfold extra
  ipra_rw [eqb_of_ne (Common.ne_of_lt hi),zero_mul,monus_zero,one_mul,zero_add]

theorem extra_last (p x : PTm n) : Γ ⊢[PRAAx] extra p x (pred p) ≐ x := by
  unfold extra
  ipra_rw [eqb_of_eq (.eqRefl (pred p)),one_mul,monus_self,zero_mul,add_zero]

theorem pred_pos (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] le one (pred p) :=
  Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (pos h)) (base h))

theorem root_of_fixed (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x)
    (e : Γ ⊢[PRAAx] power p d H x p ≐ x) : Γ ⊢[PRAAx] power p d H x (pred p) ≐ one := by
  refine cancel h hx (power_lt h _ _) (identity h).andE₁ ?_
  refine (comm h _ _).eqTrans ((advance p d H x (pred p)).eqSymm.eqTrans ?_)
  refine Prf.eqTrans ?_ (e.eqTrans (right_one h hx.andE₁).eqSymm)
  ipra_rw [(Common.pos_of_one_le (pos h)).eqSymm] using [subst_power]

theorem list_bound (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) :
    Γ ⊢[PRAAx] Permutation.rangeAll fixedList (pred p) (args p d H x) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [h] using [subst_valid,subst_args]
  exact lt_congr (fixed_list_at _ _ _ _ _).eqSymm (.eqRefl _) (root_index_lt h (pred_pos h) _)

#print axioms fixed_list_at
#print axioms root_of_fixed
#print axioms list_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
