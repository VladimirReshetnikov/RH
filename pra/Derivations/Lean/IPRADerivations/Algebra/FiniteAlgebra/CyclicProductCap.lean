import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.EvalTactics

/-! # A bound on the codes of iterated cyclic products

At each step take the maximum product code on the whole rectangle
of possible inputs. Adding the previous bound keeps shorter products
in range as well. Both endpoints of each interval are included. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d F A k a b c : PTm n}

private def productBody : PTm 2 :=
  times (fstT (var 1)) (sndT (var 1)) (var 0)

private def rowBody : PTm 2 :=
  mx productBody (succ (sndT (var 1))) (pairT (fstT (var 1)) (var 0))

private theorem product_at (d a b : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody b (pairT d a) ≐ times d a b := by
  ipra_eval [productBody,subst_times]

private theorem row_at (d F a : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody a (pairT d F) ≐ mx productBody (succ F) (pairT d a) := by
  ipra_eval [rowBody,subst_mx,subst_pairT]

def step (d F c : PTm n) := c + mx rowBody (succ c) (pairT d F)
ipra_subst step [subst_mx,subst_pairT]

theorem times_le_step (d : PTm n) (ha : Γ ⊢[PRAAx] le a c) (hb : Γ ⊢[PRAAx] le b F) :
    Γ ⊢[PRAAx] le (times d a b) (step d F c) := by
  have inner := le_mx productBody (x := pairT d a) (Order.lt_succ_of_le hb)
  have outer := le_mx rowBody (x := pairT d F) (Order.lt_succ_of_le ha)
  exact le_trans (le_congr (product_at d a b) (.eqRefl _) inner)
    (le_trans (le_congr (row_at d F a) (.eqRefl _) outer) (le_add_left _ c))

private def capBase : PTm 1 := sndT (var 0)
private def capStep : PTm 3 :=
  step (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 1)

def cap (d F A k : PTm n) := ap2 (rec2 capBase capStep) k (pairT (pairT d F) A)
ipra_subst cap [subst_pairT]

theorem cap_zero (d F A : PTm n) : Γ ⊢[PRAAx] cap d F A zero ≐ A := by
  refine (rec2_zero capBase capStep (pairT (pairT d F) A)).eqTrans ?_
  ipra_eval [capBase]

theorem cap_succ (d F A k : PTm n) :
    Γ ⊢[PRAAx] cap d F A (succ k) ≐ step d F (cap d F A k) := by
  refine (rec2_succ capBase capStep k (pairT (pairT d F) A)).eqTrans ?_
  ipra_eval [capStep,subst_step]

theorem cap_le_succ (d F A k : PTm n) :
    Γ ⊢[PRAAx] le (cap d F A k) (cap d F A (succ k)) :=
  le_congr (.eqRefl _) (cap_succ d F A k).eqSymm (le_add_right _ _)

theorem times_le_succ (ha : Γ ⊢[PRAAx] le a (cap d F A k)) (hb : Γ ⊢[PRAAx] le b F) :
    Γ ⊢[PRAAx] le (times d a b) (cap d F A (succ k)) :=
  le_congr (.eqRefl _) (cap_succ d F A k).eqSymm (times_le_step d ha hb)

#print axioms times_le_step
#print axioms cap_zero
#print axioms cap_succ
#print axioms cap_le_succ
#print axioms times_le_succ

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
