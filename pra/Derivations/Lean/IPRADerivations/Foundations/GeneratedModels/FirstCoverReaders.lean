import IPRADerivations.Core.Descent
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.GeneratedModels.FirstCoverCode

/-! # Reading a family of first covers at a computed stage

A binary tag chooses the list at each stage. The two lookup programs
take a pair of a stage and a row number, with the same generator input
as the radix program. The evaluation laws also allow a packed input. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def stageArgs (tag : PTm 2) (y : PTm 1) (j z : PTm n) :=
  pairT (inst2 tag j z) (inst1 y z)

variable (R : PTm 3) (tag : PTm 2) (b y : PTm 1)

def radix : PTm 2 :=
  length R (inst1 b (var 1)) (stageArgs tag y (var 0) (var 1))

def representative : PTm 2 :=
  entry R (inst1 b (var 1)) (stageArgs tag y (fstT (var 0)) (var 1)) (sndT (var 0))

def index : PTm 2 :=
  code R (inst1 b (var 1)) (stageArgs tag y (fstT (var 0)) (var 1)) (sndT (var 0))

theorem radix_at_input (j z : PTm n) :
    inst2 (radix R tag b y) j z =
      length R (inst1 b z) (pairT (inst2 tag j z) (inst1 y z)) := by
  change Syn.subst ![j,z] (radix R tag b y) = _
  simp only [radix,stageArgs,subst_length,subst_pairT,subst_inst1,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem representative_at_input (j a z : PTm n) :
    Γ ⊢[PRAAx] inst2 (representative R tag b y) (pairT j a) z ≐
      entry R (inst1 b z) (pairT (inst2 tag j z) (inst1 y z)) a := by
  ipra_eval! [representative,stageArgs,subst_entry,subst_inst1,subst_inst2]

theorem index_at_input (j v z : PTm n) :
    Γ ⊢[PRAAx] inst2 (index R tag b y) (pairT j v) z ≐
      code R (inst1 b z) (pairT (inst2 tag j z) (inst1 y z)) v := by
  ipra_eval! [index,stageArgs,subst_code,subst_inst1,subst_inst2]

theorem radix_at (j : PTm 1) :
    inst2 (radix R tag b y) j (var 0) = length R b (pairT (inst2 tag j (var 0)) y) := by
  rw [radix_at_input,inst1_var,inst1_var]

theorem representative_at {Δ : List (Fm PTm 1)} (j a : PTm 1) :
    Δ ⊢[PRAAx] inst2 (representative R tag b y) (pairT j a) (var 0) ≐
      entry R b (pairT (inst2 tag j (var 0)) y) a := by
  simpa only [inst1_var] using representative_at_input (Γ := Δ) R tag b y j a (var 0)

theorem index_at {Δ : List (Fm PTm 1)} (j v : PTm 1) :
    Δ ⊢[PRAAx] inst2 (index R tag b y) (pairT j v) (var 0) ≐
      code R b (pairT (inst2 tag j (var 0)) y) v := by
  simpa only [inst1_var] using index_at_input (Γ := Δ) R tag b y j v (var 0)

#print axioms radix_at_input
#print axioms representative_at_input
#print axioms index_at_input
#print axioms radix_at
#print axioms representative_at
#print axioms index_at

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
