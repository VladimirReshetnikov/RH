import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergCompanion

/-! # A bounded test for a companion matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i j A : PTm n}

private def checkRow : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  eqb (row p N N (sndT (var 1)) (var 0)) (row p N N (unit p N) (succ (var 0)))

def companionTest (p N A : PTm n) := allB checkRow (pred N) (pairT (pairT p N) A)

ipra_subst companionTest [allB]

private theorem checkRow_at (p N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 checkRow i (pairT (pairT p N) A) ≐
      eqb (row p N N A i) (row p N N (unit p N) (succ i)) := by
  ipra_eval [checkRow,subst_row,subst_unit]

theorem companionTest_intro (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (h : Γ ⊢[PRAAx] companion p N A) :
    Γ ⊢[PRAAx] companionTest p N A ≐ one := by
  refine all_intro _ ?_
  ipra_enter [hi] with [hp,hn,ha,h] using [subst_size,subst_companion]
  have k := companion_unit_row hp ha h (lt_congr (.eqRefl _) (Common.pos_of_one_le hn).eqSymm
    (Common.succ_le_succ hi))
  have r := (checkRow_at _ _ _ _).eqTrans (eqb_of_eq k)
  exact .impI (one_ne_zero _ (r.wk.eqSymm.eqTrans .hyp0))

theorem companionTest_elim (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] companionTest p N A ≐ one) : Γ ⊢[PRAAx] companion p N A := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,h] using [subst_entry,subst_companionTest]
  have r := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have k := all_elim checkRow h (Order.le_of_lt_succ (lt_congr (.eqRefl _) r hi))
  ipra_rw [checkRow_at] at k
  refine (same_row_entry (le_trans Common.one_le_two hp) (le_of_lt hi) hi hj
    (eq_of_eqb_ne k)).eqTrans ?_
  exact (unit_at hp hi hj).eqTrans (Permutation.eqb_swap
    (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm))

#print axioms companionTest_intro
#print axioms companionTest_elim

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
