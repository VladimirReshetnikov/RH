import IPRADerivations.Combinatorics.WeightedTests.SpreadPivotSearch

/-! # Read the pivot search as a scalar-injection program

The block parameter is the pair of its width and the common data.
The latter supply the modulus. Every other slot is computed. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine (code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def choose (i a b : PTm n) := monus one (sg i)*a + sg i*b

private theorem head (a b : PTm n) : Γ ⊢[PRAAx] choose zero a b ≐ a := by
  unfold choose
  ipra_rw* [sg_zero,monus_zero,one_mul,zero_mul,add_zero]

private theorem tail (i a b : PTm n) : Γ ⊢[PRAAx] choose (succ i) a b ≐ b := by
  unfold choose
  ipra_rw* [sg_succ,monus_self,one_mul,zero_mul,zero_add]

def slot (q k a i : PTm n) :=
  choose i q (choose (pred i) k (choose (pred (pred i)) (fstT a) (sndT a)))

ipra_subst slot [choose,sg]

theorem slots (q k a : PTm n) :
    Γ ⊢[PRAAx] slot q k a zero ≐ q ⋏ slot q k a one ≐ k ⋏
      slot q k a two ≐ fstT a ⋏ slot q k a (num 3) ≐ sndT a := by
  unfold slot
  refine .andI (head _ _) (.andI ?_ (.andI ?_ ?_))
  · refine (tail _ _ _).eqTrans ?_
    ipra_rw [pred_succ,head] using [choose,sg]
  · refine (tail _ _ _).eqTrans ?_
    ipra_rw* [pred_succ,tail,head] using [choose,sg]
  · refine (tail _ _ _).eqTrans ?_
    ipra_rw [pred_succ] using [choose,sg]
    refine (tail _ _ _).eqTrans ?_
    ipra_rw [pred_succ] using [choose,sg]
    change Γ ⊢[PRAAx] choose (pred (succ one)) (fstT a) (sndT a) ≐ sndT a
    ipra_rw [pred_succ one] using [choose,sg]
    exact tail zero _ _

def table (K Q : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let k := fstT z
  let q := inst2 Q zero (sndT z)
  slot q k (findPivot K q k (fstT (var 1)) z) (var 0)

def bad (K Q : PTm 2) : PTm 2 :=
  failed K (inst2 Q zero (sndT (var 1))) (fstT (var 1)) (var 0) (var 1)

theorem table_at (K Q : PTm 2) (k s t i : PTm n) :
    let q := inst2 Q zero t
    Γ ⊢[PRAAx] inst2 (table K Q) i (code s (pairT k t)) ≐
      slot q k (findPivot K q k s (pairT k t)) i := by
  intro q
  unfold AnalyticNumberTheory.GRH.SpreadResidueLine.code
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s (pairT k t)] (table K Q) ≐ _
  simp only [table,subst_slot,subst_findPivot,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_slot,subst_findPivot,subst_inst2]

theorem bad_at (K Q : PTm 2) (k s t : PTm n) :
    Γ ⊢[PRAAx] inst2 (bad K Q) s (pairT k t) ≐ failed K (inst2 Q zero t) k s (pairT k t) := by
  change Γ ⊢[PRAAx] Syn.subst ![s,pairT k t] (bad K Q) ≐ _
  simp only [bad,subst_failed,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_failed,subst_inst2]

#print axioms slots
#print axioms table_at
#print axioms bad_at

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
