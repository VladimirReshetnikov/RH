import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.ApproximateWitness

/-! # Least-score nonzero word in a centered column box

The score program receives the canonical table and an auxiliary parameter.
Add H+1 to the score at zero. A nonzero competitor of score at most H
then excludes zero without any restriction on the score assigned to zero. -/

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin argmin_spec argmin_minimal subst_argmin)
open RationalColumnHeight (height subst_height height_congr height_zero height_pos)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X d H : PTm n}

def value (F : PTm 2) (X d z : PTm n) := inst2 F (canon X d) z

def cost (F : PTm 2) (X d H z : PTm n) :=
  inst2 F X z + eqb (height X d) zero * succ H

def data (d H z : PTm n) := pairT d (pairT H z)

def costs (F : PTm 2) : PTm 2 :=
  let d := fstT (var 1 : PTm 2)
  let H := fstT (sndT (var 1 : PTm 2))
  cost F (read d H (var 0)) d H (sndT (sndT (var 1)))

def choice (F : PTm 2) (d H z : PTm n) :=
  argmin (costs F) (pred (count d H)) (data d H z)

def best (F : PTm 2) (d H z : PTm n) := read d H (choice F d H z)

ipra_subst value [subst_inst2,subst_canon]
ipra_subst cost [subst_inst2,subst_eqb,subst_height]
ipra_subst data [subst_pairT]
ipra_subst choice [subst_argmin,subst_count,subst_data]
ipra_subst best [subst_read,subst_choice]

theorem costs_at (F : PTm 2) (d H z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (costs F) k (data d H z) ≐ cost F (read d H k) d H z := by
  ipra_eval! [costs,data,subst_cost,subst_read]

theorem choice_lt (F : PTm 2) (d H z : PTm n) :
    Γ ⊢[PRAAx] lt (choice F d H z) (count d H) := by
  have pos := Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) (index_lt (Γ := Γ) zero d H))
  exact lt_of_le_of_lt (argmin_spec (costs F) (pred (count d H)) (data d H z)).andE₁
    (Common.pred_lt pos)

theorem cost_index (F : PTm 2) (z : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d)) (h : Γ ⊢[PRAAx] le (height X d) H) :
    Γ ⊢[PRAAx] cost F (read d H (index X d H)) d H z ≐ value F X d z := by
  have e := height_congr (read_integer _ _ _) ix (read_index ix h)
  have pos := le_congr (.eqRefl _) e.eqSymm (height_pos live)
  have off := eqb_of_ne (OrderTactics.ne_zero_of_one_le pos)
  exact (congrAdd (congrInst2 F (read_index_code ix h) (.eqRefl z))
    (mul_eq_zero_of_left off)).eqTrans (add_zero _)

theorem bounded_compare (F : PTm 2) (z : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d)) (h : Γ ⊢[PRAAx] le (height X d) H) :
    Γ ⊢[PRAAx] le (cost F (best F d H z) d H z) (value F X d z) :=
  le_congr (costs_at F d H z (choice F d H z))
    ((costs_at F d H z (index X d H)).eqTrans (cost_index F z ix live h))
    (argmin_minimal (costs F) (Common.le_pred_of_lt (index_lt X d H)))

theorem live_of_cost {F : PTm 2} {z : PTm n}
    (cap : Γ ⊢[PRAAx] le (cost F X d H z) H) : Γ ⊢[PRAAx] neg (vecZero X d) := by
  refine .impI (not_succ_le_self H _ ?_)
  have e := eqb_of_eq (height_zero (Prf.hyp0 : vecZero X d :: Γ ⊢[PRAAx] vecZero X d))
  exact le_congr ((congrMul e (.eqRefl (succ H))).eqTrans (one_mul _)) (.eqRefl _)
    (le_trans (le_add_left _ _) cap.wk)

theorem best_spec (F : PTm 2) (z : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d)) (h : Γ ⊢[PRAAx] le (height X d) H)
    (cap : Γ ⊢[PRAAx] le (value F X d z) H) :
    let Y := best F d H z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ neg (vecZero Y d) ⋏ le (inst2 F Y z) H := by
  have bound := le_trans (bounded_compare F z ix live h) cap
  exact .andI (read_integer _ _ _) (.andI (live_of_cost bound)
    (le_trans (le_add_right _ _) bound))

theorem best_le (F : PTm 2) (z : PTm n)
    (cap : Γ ⊢[PRAAx] le (inst2 F (best F d H z) z) H)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (lower : Γ ⊢[PRAAx] le (height X d) (value F X d z)) :
    Γ ⊢[PRAAx] le (inst2 F (best F d H z) z) (value F X d z) := by
  ipra_rcases lt_or_le (value F X d z) H as small | large with [cap,ix,live,lower]
  · exact le_trans (le_add_right _ _) (bounded_compare F z ix live (le_trans lower (le_of_lt small)))
  exact le_trans cap large

#print axioms costs_at
#print axioms choice_lt
#print axioms cost_index
#print axioms bounded_compare
#print axioms live_of_cost
#print axioms best_spec
#print axioms best_le

end LeanProofs.IPRA.Analysis.RationalColumnSearch
