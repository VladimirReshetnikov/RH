import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBound
import IPRADerivations.Core.Search

/-! Encode the finite chart records (ambient class, mark,
orientation). A record is active exactly when the three indices
are in range. The search space is bounded using the computed sum
of the mark counts and the common group-order denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAtlas

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Atlas where
  rows : PTm 1
  denominator : PTm 1
  source : PTm 2
  ambient : PTm 2
  sourceOrder : PTm 2
  ambientOrder : PTm 2
  marks : PTm 2
  weight : PTm 2
  label : PTm 2
  relative : PTm 2

def count (A : Atlas) (x : PTm n) := inst1 A.rows x

def common (A : Atlas) (x : PTm n) := inst1 A.denominator x

def record (t p r : PTm n) := pairT t (pairT p r)

def owner (d : PTm n) := fstT d

def mark (d : PTm n) := fstT (sndT d)

def orientation (d : PTm n) := sndT (sndT d)

def width (A : Atlas) (d x : PTm n) := inst2 A.weight (mark d) (pairT (owner d) x)

def label (A : Atlas) (d x : PTm n) :=
  inst2 A.label (orientation d) (pairT (mark d) (pairT (owner d) x))

def bound (A : Atlas) (x : PTm n) :=
  succ (record (count A x) (ap2 (sumF A.marks) (count A x) x) (common A x))

def live (A : Atlas) (d x : PTm n) :=
  lt (owner d) (count A x) ⋏ lt (mark d) (inst2 A.marks (owner d) x) ⋏
    le one (width A d x) ⋏ lt (width A d x * orientation d) (common A x)

def cost (A : Atlas) (d x : PTm n) :=
  monus (succ (owner d)) (count A x) + monus (succ (mark d)) (inst2 A.marks (owner d) x)
    + (monus one (width A d x) + monus (succ (width A d x * orientation d)) (common A x))

ipra_subst count [subst_inst1]
ipra_subst common [subst_inst1]
ipra_subst record
ipra_subst owner
ipra_subst mark
ipra_subst orientation
ipra_subst width [subst_mark,subst_owner]
ipra_subst label [subst_mark,subst_owner,subst_orientation]
ipra_subst bound [subst_record,subst_count,subst_common]
ipra_subst live [subst_count,subst_common,subst_owner,subst_mark,subst_orientation,subst_width]
ipra_subst cost [subst_count,subst_common,subst_owner,subst_mark,subst_orientation,subst_width]

theorem owner_at (t p r : PTm n) : Γ ⊢[PRAAx] owner (record t p r) ≐ t := fst_pair _ _

theorem mark_at (t p r : PTm n) : Γ ⊢[PRAAx] mark (record t p r) ≐ p :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem orientation_at (t p r : PTm n) : Γ ⊢[PRAAx] orientation (record t p r) ≐ r :=
  (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

theorem width_at (A : Atlas) (t p r x : PTm n) :
    Γ ⊢[PRAAx] width A (record t p r) x ≐ inst2 A.weight p (pairT t x) := by
  unfold width
  ipra_rw [mark_at,owner_at]

theorem label_at (A : Atlas) (t p r x : PTm n) :
    Γ ⊢[PRAAx] label A (record t p r) x ≐ inst2 A.label r (pairT p (pairT t x)) := by
  unfold label
  ipra_rw [orientation_at,mark_at,owner_at]

theorem live_at (A : Atlas) (t p r x : PTm n) (ht : Γ ⊢[PRAAx] lt t (count A x))
    (hp : Γ ⊢[PRAAx] lt p (inst2 A.marks t x))
    (hs : Γ ⊢[PRAAx] le one (inst2 A.weight p (pairT t x)))
    (hr : Γ ⊢[PRAAx] lt (inst2 A.weight p (pairT t x)*r) (common A x)) :
    Γ ⊢[PRAAx] live A (record t p r) x := by
  unfold live
  ipra_rw [owner_at,mark_at,orientation_at,width_at]
  exact .andI ht (.andI hp (.andI hs hr))

theorem fits (A : Atlas) (t p r x : PTm n) (h : Γ ⊢[PRAAx] live A (record t p r) x) :
    Γ ⊢[PRAAx] lt (record t p r) (bound A x) := by
  unfold live at h
  ipra_rw [owner_at,mark_at,orientation_at,width_at] at h
  ipra_rcases h as ⟨ht,hp,hs,hr⟩
  have pm := le_trans (le_of_lt hp) (sum_term_le A.marks ht)
  have rr := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right r hs)) (le_of_lt hr)
  exact Common.succ_le_succ (pairT_mono (le_of_lt ht) (pairT_mono pm rr))

theorem zero_cost (A : Atlas) (d x : PTm n) (h : Γ ⊢[PRAAx] live A d x) :
    Γ ⊢[PRAAx] cost A d x ≐ zero := by
  unfold live lt le at h
  unfold cost
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂]
  ipra_ring

theorem of_zero_cost (A : Atlas) (d x : PTm n) (h : Γ ⊢[PRAAx] cost A d x ≐ zero) :
    Γ ⊢[PRAAx] live A d x := by
  have a := Common.add_eq_zero_left h
  have b := Common.add_eq_zero_right h
  exact .andI (Common.add_eq_zero_left a)
    (.andI (Common.add_eq_zero_right a) (.andI (Common.add_eq_zero_left b) (Common.add_eq_zero_right b)))

#print axioms fits
#print axioms of_zero_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAtlas
