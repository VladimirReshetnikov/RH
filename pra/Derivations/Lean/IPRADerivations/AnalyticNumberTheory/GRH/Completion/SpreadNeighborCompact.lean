import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborQuotient

/-! Reindex the trace forms, frames and shell targets by the least
representatives. Ambient forms use the current quotient. Split
target forms use the preceding quotient on complement indices.
Chart programs in the input are indexed by the compact lists. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadNeighborFiniteGroup (metric form subst_form)
open SpreadNeighborGramFrame (subst_diagonal subst_frame)
open SpreadNeighborIdentity (regular subst_regular subst_normal)
open SpreadNeighborLattice (isometry subst_isometry)
open SpreadNeighborTraceForm (subst_pull)
open SpreadMatrixTrace (subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactCounts (A : Program) : PTm 1 := A.classesAt (var 0)

def lookup (A : Program) (F : PTm 2) : PTm 2 := inst2 F (A.reprAt (var 0) (var 1)) (var 1)

def target (A : Program) : PTm 2 :=
  let x := sndT (var 1)
  inst2 A.params.targets (var 0) (pairT (A.reprAt (fstT (var 1)) x) x)

def replace (A : Program) (z t x : PTm n) :=
  pairT z (pairT (A.reprAt t (sel z (inst1 previous x) x)) x)

def forms (A : Program) : PTm 2 :=
  let y := sndT (var 1)
  inst2 A.base.forms (var 0) (A.replace (fstT (var 1)) (fstT y) (sndT y))

def compact (A : Program) : Program :=
  { A with
    params := { A.params with targets := A.target }
    base := { A.base with
      atlas := { A.base.atlas with rows := A.compactCounts }
      frames := ⟨A.lookup A.base.frames.columns, A.lookup A.base.frames.dual⟩
      forms := A.forms }}

ipra_subst replace [subst_reprAt,sel,subst_inst1]

theorem count_at (A : Program) (x : PTm n) : inst1 A.compact.counts x = A.classesAt x := by
  change Syn.subst ![x] A.compactCounts = _
  simp only [compactCounts,subst_classesAt,Syn.subst_var,Matrix.cons_val_zero]

theorem lookup_at (A : Program) (F : PTm 2) (s x : PTm n) :
    inst2 (A.lookup F) s x = inst2 F (A.reprAt s x) x := by
  ipra_eval [lookup,subst_reprAt]

theorem target_at (A : Program) (k s x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.target k (pairT s x) ≐ inst2 A.params.targets k (pairT (A.reprAt s x) x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT s x] A.target ≐ _
  simp only [target,subst_inst2,subst_pairT,subst_reprAt,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_reprAt]

theorem forms_at (A : Program) (k z s x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.forms k (pairT z (pairT s x)) ≐
      inst2 A.base.forms k (A.replace z s x) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT z (pairT s x)] A.forms ≐ _
  simp only [forms,subst_inst2,subst_replace,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_replace]

theorem ambient_at (A : Program) (k s x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.forms k (pairT zero (pairT s x)) ≐
      inst2 A.base.forms k (pairT zero (pairT (A.reprAt s x) x)) := by
  refine (forms_at _ _ _ _ _).eqTrans (congrInst2 _ (.eqRefl _) (congrPairT (.eqRefl _)
    (congrPairT ?_ (.eqRefl _))))
  ipra_rw [sel_zero (.eqRefl zero)] using [subst_reprAt]

theorem split_at (A : Program) (k s x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.forms k (pairT one (pairT s x)) ≐
      inst2 A.base.forms k (pairT one (pairT (A.reprAt s (inst1 previous x)) x)) := by
  refine (forms_at _ _ _ _ _).eqTrans (congrInst2 _ (.eqRefl _) (congrPairT (.eqRefl _)
    (congrPairT ?_ (.eqRefl _))))
  ipra_rw [sel_one (.eqRefl one)] using [subst_reprAt]

variable {A : Program} {x s t M N X Y : PTm n}

theorem metric_at (A : Program) (s x : PTm n) (L N C : PTm n)
    (h : Γ ⊢[PRAAx] metric A.base.frames A.base.forms L N C (A.reprAt s x) x) :
    Γ ⊢[PRAAx] metric A.compact.base.frames A.forms L N C s x := by
  dsimp only [metric,form,compact]
  rw [lookup_at,lookup_at]
  ipra_rw [ambient_at] using [subst_frame,subst_diagonal]
  exact h

theorem regular_at (h : Γ ⊢[PRAAx] regular A.base.forms M N (pairT (A.reprAt s x) x)) :
    Γ ⊢[PRAAx] regular A.forms M N (pairT s x) := by
  ipra_enter [hk] with [h] using [subst_regular,subst_reprAt,subst_normal]
  ipra_rw [ambient_at] using [subst_normal]
  ipra_elim h at (var 0) with [hk] using [subst_normal]

theorem small (hs : Γ ⊢[PRAAx] lt s (inst1 A.compact.counts x)) :
    Γ ⊢[PRAAx] lt s (A.classesAt x) := by rw [← count_at]; exact hs

theorem level_at (h : Γ ⊢[PRAAx] A.level x) : Γ ⊢[PRAAx] A.compact.level x := by
  ipra_enter [hs] with [h] using [subst_level,subst_checked]
  have a := checked_at h (kept (small hs)).andE₁
  exact .andI a.andE₁ (.andI (metric_at A _ _ _ _ _ a.andE₂.andE₁) (regular_at a.andE₂.andE₂))

theorem original_isometry (h : Γ ⊢[PRAAx] isometry A.forms M N (pairT s x) (pairT t x) X Y) :
    Γ ⊢[PRAAx] isometry A.base.forms M N
      (pairT (A.reprAt s x) x) (pairT (A.reprAt t x) x) X Y := by
  ipra_obtain ⟨a,b,c,d⟩ := h
  refine .andI a (.andI b (.andI c ?_))
  ipra_enter [hk] using [subst_reprAt,subst_same,subst_pull]
  ipra_rw [← ambient_at A (var 0) (Syn.shift t) (Syn.shift x),
    ← ambient_at A (var 0) (Syn.shift s) (Syn.shift x)] using [subst_same,subst_pull]
  have w := d.allOpen.wk.impE hk
  simpa only [Syn.shift,subst_pairT,PTm.subst_zero] using w

#print axioms split_at
#print axioms level_at
#print axioms original_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
