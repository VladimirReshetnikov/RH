import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius
import IPRADerivations.Probability.UnionUtility

/-! Select a word of largest multiplicative order by maximizing
over the predecessors of the nonzero field elements. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Probability.UnionUtility (Ag argmax)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderAt : PTm 2 :=
  let z := var 1
  order (fstT z) (fstT (sndT z)) (sndT (sndT z)) (succ (var 0))

def maximal (p d H : PTm n) :=
  succ (Ag orderAt (size p d) (pairT p (pairT d H)))

ipra_subst maximal [Ag,subst_ap2]

theorem order_at (p d H i : PTm n) :
    Γ ⊢[PRAAx] inst2 orderAt i (pairT p (pairT d H)) ≐ order p d H (succ i) := by
  ipra_eval [orderAt,subst_order]

variable {p d H a : PTm n}

theorem to_index (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] lt (pred a) (size p d) := by
  ipra_le! with [cardinality h,ha.andE₁,Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero ha.andE₂)]

theorem maximum (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] member p d (maximal p d H) ⋏ le (order p d H a) (order p d H (maximal p d H)) := by
  have i := to_index h ha
  have u := Common.pos_of_one_le (size_pos h)
  ipra_rw [u] at i
  have m := argmax orderAt (x := pairT p (pairT d H)) i
  ipra_rw [u.eqSymm,order_at,order_at] at m using [Ag,subst_ap2,subst_inst2]
  refine .andI (from_index h m.andE₁) ?_
  ipra_rw [Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero ha.andE₂)] using [subst_order]
  exact m.andE₂

theorem maximal_mem (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] member p d (maximal p d H) :=
  (maximum h (identity h)).andE₁

#print axioms maximum
#print axioms maximal_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
