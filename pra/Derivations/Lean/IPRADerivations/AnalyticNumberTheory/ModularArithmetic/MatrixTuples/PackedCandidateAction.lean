import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaling

/-! # Compatibility of candidate functions with adjoining a coefficient

For coefficient zero the old function stays unchanged. For a nonzero
coefficient the new function is computed on a scaled candidate, and
the output is obtained by right multiplication. The input function
can be a translate of the old function. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d k j i a y z : PTm n} {U V T : PTm 2}

def keeps (U : PTm 2) (p m d j y : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    inst2 U (var 0) (pairT (succ (Syn.shift j)) (Syn.shift y)) ≐
    inst2 U (var 0) (pairT (Syn.shift j) (Syn.shift y)))

def advance (p m d j a H i : PTm n) := extended p m d j a (scaled p m d j H i)

def covariantAt (U V : PTm 2) (p m d k j y a H : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    inst2 U (advance (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)
        (Syn.shift a) (Syn.shift H) (var 0)) (pairT (succ (Syn.shift j)) (Syn.shift y)) ≐
    mul (Syn.shift p) (Syn.shift k) (Syn.shift d) (Syn.shift d)
      (inst2 V (var 0) (pairT (Syn.shift j) (Syn.shift y))) (Syn.shift H))

def covariant (U V T : PTm 2) (p m d k j y z : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    covariantAt U V (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift k)
      (Syn.shift j) (Syn.shift y) (var 0) (inst2 T (var 0) (Syn.shift z)))

ipra_subst keeps [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_inst2]
ipra_subst advance [subst_extended,subst_scaled]
ipra_subst covariantAt [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_advance,subst_inst2,subst_mul]
ipra_subst covariant [Syn.shift_subst,Syn.subst_shift,subst_covariantAt,subst_inst2]

theorem keeps_at (h : Γ ⊢[PRAAx] keeps U p m d j y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 U i (pairT (succ j) y) ≐ inst2 U i (pairT j y) := by
  unfold keeps at h
  ipra_elim h at i with [hi] using [subst_candidates,subst_inst2]

theorem covariant_at (h : Γ ⊢[PRAAx] covariant U V T p m d k j y z)
    (ha : Γ ⊢[PRAAx] le one a) (hs : Γ ⊢[PRAAx] lt a (pw p d))
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 U (advance p m d j a (inst2 T a z) i) (pairT (succ j) y) ≐
      mul p k d d (inst2 V i (pairT j y)) (inst2 T a z) := by
  have e : Γ ⊢[PRAAx] covariantAt U V p m d k j y a (inst2 T a z) := by
    unfold covariant at h
    ipra_elim h at a with [ha,hs] using [subst_covariantAt,subst_inst2]
  unfold covariantAt at e
  ipra_elim e at i with [hi] using [subst_candidates,subst_advance,subst_inst2,subst_mul]

#print axioms covariant_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
