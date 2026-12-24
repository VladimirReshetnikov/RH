import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.ApproximateWitness
import IPRADerivations.Foundations.GuardedTotalization

/-! # Minimum over a nonempty set of admissible indices

Assign each rejected index the successor of the score of a known
admissible index. No uniform bound on the scores is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.AdmissibleMinimum

open_ipra
open ApproximateWitness (argmin argmin_spec argmin_minimal subst_argmin)
open GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j k K z : PTm n}

private def cost (score flag : PTm 2) : PTm 2 :=
  sel (eqb (inst2 flag (var 0) (sndT (var 1))) zero) (fstT (var 1))
    (inst2 score (var 0) (sndT (var 1)))

def choose (score flag : PTm 2) (j K z : PTm n) :=
  argmin (cost score flag) (pred K) (pairT (succ (inst2 score j z)) z)

ipra_subst choose [subst_argmin,PTm.subst_pred,subst_pairT,PTm.subst_succ,subst_inst2]

private theorem cost_at (score flag : PTm 2) (i a z : PTm n) :
    Γ ⊢[PRAAx] inst2 (cost score flag) i (pairT a z) ≐
      sel (eqb (inst2 flag i z) zero) a (inst2 score i z) := by
  ipra_eval! [cost,sel,subst_eqb,subst_inst2]

private theorem bound (score flag : PTm 2) (j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k K) (ok : Γ ⊢[PRAAx] neg (inst2 flag k z ≐ zero)) :
    let i := choose score flag j K z
    Γ ⊢[PRAAx] le (sel (eqb (inst2 flag i z) zero) (succ (inst2 score j z))
      (inst2 score i z)) (inst2 score k z) := by
  intro i
  let a := succ (inst2 score j z)
  exact le_congr (cost_at score flag i a z)
    ((cost_at score flag k a z).eqTrans (sel_zero (eqb_of_ne ok)))
    (argmin_minimal (cost score flag) (Common.le_pred_of_lt hk))

theorem choose_spec (score flag : PTm 2) (hj : Γ ⊢[PRAAx] lt j K)
    (active : Γ ⊢[PRAAx] neg (inst2 flag j z ≐ zero)) :
    let i := choose score flag j K z
    Γ ⊢[PRAAx] lt i K ⋏ neg (inst2 flag i z ≐ zero) := by
  intro i
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le j) hj)
  refine .andI (lt_of_le_of_lt (argmin_spec (cost score flag) (pred K)
    (pairT (succ (inst2 score j z)) z)).andE₁ (Common.pred_lt pos))
    (.impI (not_succ_le_self (inst2 score j z) _ ?_))
  exact le_congr (sel_one (eqb_of_eq Prf.hyp0)) (.eqRefl _) (bound score flag j hj active).wk

theorem choose_minimal (score flag : PTm 2) (hj : Γ ⊢[PRAAx] lt j K)
    (active : Γ ⊢[PRAAx] neg (inst2 flag j z ≐ zero))
    (hk : Γ ⊢[PRAAx] lt k K) (ok : Γ ⊢[PRAAx] neg (inst2 flag k z ≐ zero)) :
    Γ ⊢[PRAAx] le (inst2 score (choose score flag j K z) z) (inst2 score k z) :=
  le_congr (sel_zero (eqb_of_ne (choose_spec score flag hj active).andE₂))
    (.eqRefl _) (bound score flag j hk ok)

#print axioms subst_choose
#print axioms choose_spec
#print axioms choose_minimal

end LeanProofs.IPRA.Foundations.AdmissibleMinimum
