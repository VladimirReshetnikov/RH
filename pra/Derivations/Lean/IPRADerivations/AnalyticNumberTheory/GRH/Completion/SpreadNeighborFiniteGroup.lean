import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborInverseBound

/-! Finite class and automorphism tests.

The zeroth trace form of each ambient class has a supplied Gram
factorization with a dual frame. Only these finite data and their
diagonal caps are used to limit the isometry search. The actual
classification test checks all M trace forms and both inverse
identities. It asks for the canonical product code X = X(YX), so
unused data in an arbitrary presentation create no duplicate entries.
This is a criterion for given representatives and lists, not a
construction of the representatives of a genus. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteGroup

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborAtlas (Atlas count subst_count)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborGroup (classifies subst_classifies occurs subst_occurs complete)
open SpreadNeighborLattice (isometry subst_isometry preserves)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborCodeBound (bound subst_bound)
open SpreadNeighborGramFrame (frame subst_frame diagonal subst_diagonal product)
open SpreadNeighborInverseBound (normalize subst_normalize restored normalize_isometry inverse_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Frames where
  columns : PTm 2
  dual : PTm 2

def form (T : PTm 2) (s x : PTm n) := inst2 T zero (pairT zero (pairT s x))

def metric (F : Frames) (T : PTm 2) (L N C s x : PTm n) :=
  diagonal (form T s x) N C ⋏ frame (form T s x)
    (inst2 F.columns s x) (inst2 F.dual s x) L N C

def backward (U : Matrices) (A : Atlas) (T : PTm 2) (M N C x s t X : PTm n) :=
  Fm.all (le (var 0) (bound (Syn.shift N) (Syn.shift C)) ⟶
    normalize (var 0) (Syn.shift X) (Syn.shift N) ≐ Syn.shift X ⟶
    classifies U A T (Syn.shift M) (Syn.shift N) (Syn.shift x)
      (Syn.shift s) (Syn.shift t) (Syn.shift X) (var 0))

def forward (U : Matrices) (A : Atlas) (T : PTm 2) (M N C x s t : PTm n) :=
  Fm.all (le (var 0) (bound (Syn.shift N) (Syn.shift C)) ⟶
    backward U A T (Syn.shift M) (Syn.shift N) (Syn.shift C) (Syn.shift x)
      (Syn.shift s) (Syn.shift t) (var 0))

def targets (U : Matrices) (A : Atlas) (T : PTm 2) (M N C x s : PTm n) :=
  Fm.all (lt (var 0) (count A (Syn.shift x)) ⟶ forward U A T
    (Syn.shift M) (Syn.shift N) (Syn.shift C) (Syn.shift x) (Syn.shift s) (var 0))

def checks (F : Frames) (U : Matrices) (A : Atlas) (T : PTm 2) (L M N C x : PTm n) :=
  lt zero M ⋏ Fm.all (lt (var 0) (count A (Syn.shift x)) ⟶
    metric F T (Syn.shift L) (Syn.shift N) (Syn.shift C) (var 0) (Syn.shift x) ⋏
    targets U A T (Syn.shift M) (Syn.shift N) (Syn.shift C) (Syn.shift x) (var 0))

ipra_subst form
ipra_subst metric [subst_diagonal,subst_frame,subst_form]
ipra_subst backward [Syn.subst_shift,Syn.shift_subst,subst_bound,subst_normalize,subst_classifies]
ipra_subst forward [Syn.subst_shift,Syn.shift_subst,subst_bound,subst_backward]
ipra_subst targets [Syn.subst_shift,Syn.shift_subst,subst_count,subst_forward]
ipra_subst checks [Syn.subst_shift,Syn.shift_subst,subst_count,subst_metric,subst_targets]

variable {F : Frames} {U : Matrices} {A : Atlas} {T : PTm 2} {L M N C x s t X Y : PTm n}

theorem at_class (h : Γ ⊢[PRAAx] checks F U A T L M N C x) (hs : Γ ⊢[PRAAx] lt s (count A x)) :
    Γ ⊢[PRAAx] metric F T L N C s x ⋏ targets U A T M N C x s := by
  have r := h.andE₂
  ipra_elim r at s with [hs] using [subst_count,subst_metric,subst_targets]

theorem checked (h : Γ ⊢[PRAAx] targets U A T M N C x s) (ht : Γ ⊢[PRAAx] lt t (count A x))
    (a : Γ ⊢[PRAAx] le X (bound N C)) (b : Γ ⊢[PRAAx] le Y (bound N C))
    (fixed : Γ ⊢[PRAAx] normalize Y X N ≐ X) :
    Γ ⊢[PRAAx] classifies U A T M N x s t X Y := by
  have v : Γ ⊢[PRAAx] forward U A T M N C x s t := by
    ipra_elim h at t with [ht] using [subst_count,subst_forward]
  have w : Γ ⊢[PRAAx] backward U A T M N C x s t X := by
    ipra_elim v at X with [a] using [subst_bound,subst_backward]
  ipra_elim w at Y with [b,fixed] using [subst_bound,subst_normalize,subst_classifies]

theorem first (a : Γ ⊢[PRAAx] lt zero M)
    (p : Γ ⊢[PRAAx] preserves T M N (pairT zero (pairT s x)) (pairT zero (pairT t x)) X) :
    Γ ⊢[PRAAx] same (pull (form T t x) X N) (form T s x) N N := by
  unfold form
  ipra_elim p at zero with [a] using [subst_same,subst_pull]

theorem locate (G K : PTm n) (h : Γ ⊢[PRAAx] checks F U A T L M N C x)
    (hs : Γ ⊢[PRAAx] lt s (count A x)) (ht : Γ ⊢[PRAAx] lt t (count A x))
    (e : Γ ⊢[PRAAx] isometry T M N (pairT s x) (pairT t x) (rightMap G K N N N) Y) :
    Γ ⊢[PRAAx] (t ≐ s) ⋏ occurs U.symmetry (inst2 A.ambientOrder t x) (pairT t x)
      (rightMap G K N N N) := by
  have a := at_class h hs
  have b := (at_class h ht).andE₁
  have g := first h.andE₁ e.andE₂.andE₂.andE₂
  have small := product G K b.andE₂ g a.andE₁.andE₁ e.andE₁
  have small' := inverse_bound b.andE₂ b.andE₁ a.andE₁.andE₂ e.andE₂.andE₂.andE₁ e.andE₂.andE₁ g
  have fixed := SpreadNeighborProductCode.fixed (restored e.andE₂.andE₂.andE₁)
  exact (((checked a.andE₂ ht small small' fixed).impE hs).impE ht).impE (normalize_isometry e)

theorem sufficient (h : Γ ⊢[PRAAx] checks F U A T L M N C x) :
    Γ ⊢[PRAAx] complete U A T M N x := by
  ipra_enter [hs,ht,e] with [h] using [subst_checks,subst_count,subst_isometry,subst_occurs,subst_rightMap]
  exact locate _ _ h hs ht e

#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteGroup
