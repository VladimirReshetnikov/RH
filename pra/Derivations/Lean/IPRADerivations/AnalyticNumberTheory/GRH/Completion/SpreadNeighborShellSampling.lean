import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompactShell

/-! Charge distinct trial vectors to the enumerated square shell.
A decoder reads the trial index from the canonical column. It does
not need to recognize any other vector. The trials themselves need
no bound on their codes or coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling

open_ipra
open SpreadNeighborColumn (canonical subst_canonical)
open SpreadNeighborSquareShell (shell subst_shell)
open SpreadNeighborShellList (position subst_position)
open SpreadNeighborShellProgram (Parameters marks vectors)
open SpreadResidueInjection (count_lower)
open SpreadNeighborMetricProgram (Chart)
open SpreadNeighborMetricProgram.Chart (chains subst_chains subst_root)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tests (T V U H : PTm 2) (M N q x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    let X := inst2 U (var 0) (Syn.shift x)
    shell T V (Syn.shift M) (Syn.shift N) X (Syn.shift x) ⋏
      (inst2 H (canonical X (Syn.shift N)) (Syn.shift x) ≐ var 0))

ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_shell,subst_canonical]

def assign (P : Parameters) (T U : PTm 2) (dim : PTm 1) : PTm 2 :=
  let y := sndT (var 1)
  position T P.targets (inst1 P.forms y) (inst1 dim y) (inst2 U (var 0) (var 1)) (var 1)

def decode (P : Parameters) (T H : PTm 2) (dim : PTm 1) : PTm 2 :=
  inst2 H (inst2 (vectors P T dim) (var 0) (var 1)) (var 1)

theorem assign_at (P : Parameters) (T U : PTm 2) (dim : PTm 1) (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (assign P T U dim) j (pairT t y) ≐
      position T P.targets (inst1 P.forms y) (inst1 dim y) (inst2 U j (pairT t y)) (pairT t y) := by
  ipra_eval [assign,subst_position,subst_inst1]

theorem decode_at (P : Parameters) (T H : PTm 2) (dim : PTm 1) (j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (decode P T H dim) j x ≐ inst2 H (inst2 (vectors P T dim) j x) x := by
  change Γ ⊢[PRAAx] Syn.subst ![j,x] (decode P T H dim) ≐ _
  simp only [decode,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem sampled (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (U H : PTm 2) (t i x q : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] chains Z ((K.schedule Z A seed).sized seed) x)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    let B := (K.prepared Z A seed).sized seed
    let P := B.compact.params
    let y := pairT (succ i) x
    (Γ ⊢[PRAAx] lt t (inst1 B.compact.counts y)) →
    (Γ ⊢[PRAAx] tests B.forms P.targets U H (inst1 P.forms y) (inst1 Z.size y) q (pairT t y)) →
    (Γ ⊢[PRAAx] le q (inst2 (marks P B.forms Z.size) t y)) := by
  intro B P y ht u
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower (assign P B.forms U Z.size) (decode P B.forms H Z.size) one q _ (pairT t y) zero one ?_)
  dsimp only [y] at ht u ⊢
  ipra_enter [hj] with [h,v,hi,ht] using [subst_chains,subst_root,subst_inst1]
  have r := u.allOpen.wk.impE hj
  simp only [Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at r
  have c := K.compact_coverage Z A seed _ _ _ _ h v hi ht r.andE₁
  ipra_rw [assign_at,decode_at,c.andE₂]
  exact .andI c.andE₁ (.andI r.andE₂ (by simp [inst2]; exact le_refl _))

#print axioms sampled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling
