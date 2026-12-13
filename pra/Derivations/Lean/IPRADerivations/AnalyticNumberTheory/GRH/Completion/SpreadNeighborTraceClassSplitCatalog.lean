import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPrepared

/-! Separate ordinary integrality and denominator tests from the marked maps. A uniform list bound can include the search sentinel to cover arbitrary destinations. For in-range indices the shorter list suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceReduction (level)
open SpreadNeighborRankWeights.Program (kept)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (tB eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection (nB)
variable (Y : Family) (X W : PTm 1) (J : Program) (H : PTm 2)

def valid (a z : PTm n) :=
  let d := inst2 H a z
  le one d ⋏ le d (inst1 W z) ⋏ admissible (compiled Y (level X)) a z d

def catalog (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ valid Y X W H (var 0) (Syn.shift z))

ipra_subst valid [subst_admissible,subst_inst2,subst_inst1]
ipra_subst catalog [Syn.subst_shift,Syn.shift_subst,subst_valid]

theorem from_catalog {N : PTm n} (i t x : PTm n)
    (e : Y.split = schedule X (wide Y W))
    (h : Γ ⊢[PRAAx] catalog Y X W H N (pairT i x))
    (ht : Γ ⊢[PRAAx] lt (J.reprAt t (pairT i x)) N) :
    Γ ⊢[PRAAx] ready (compiled Y (level X)) J H t (pairT i x) := by
  have v : Γ ⊢[PRAAx] valid Y X W H (J.reprAt t (pairT i x)) (pairT i x) := by
    ipra_elim h at (J.reprAt t (pairT i x)) with [ht] using [subst_valid]
  refine .andI v.andE₁ (.andI (lt_of_le_of_lt v.andE₂.andE₁ ?_) v.andE₂.andE₂)
  change Γ ⊢[PRAAx] lt (inst1 W (pairT i x)) (inst1 Y.split (pairT i x))
  rw [e]
  refine lt_of_le_of_lt ?_ (stage_prime X (wide Y W) i x).andE₂.andE₂
  change Γ ⊢[PRAAx] le _ (Syn.subst ![pairT i x] (wide Y W))
  rw [wide,PTm.subst_add]
  exact le_add_left _ _

theorem kept_ready (i t x : PTm n) (e : Y.split = schedule X (wide Y W))
    (h : Γ ⊢[PRAAx] catalog Y X W H (inst1 J.counts (pairT i x)) (pairT i x))
    (ht : Γ ⊢[PRAAx] lt t (J.classesAt (pairT i x))) :
    Γ ⊢[PRAAx] ready (compiled Y (level X)) J H t (pairT i x) :=
  from_catalog Y X W J H i t x e h (SpreadNeighborRankWeights.Program.kept (A := J) ht).andE₁

theorem bounded_name (t z : PTm n) :
    Γ ⊢[PRAAx] le (J.reprAt t z) (inst1 J.counts z) :=
  (Search.search_spec (f := nB (tB (eqK J.lead (var 0)))) (inst1 J.counts z) zero (pairT t z)).andE₁

theorem all_ready (i t x : PTm n) (e : Y.split = schedule X (wide Y W))
    (h : Γ ⊢[PRAAx] catalog Y X W H (succ (inst1 J.counts (pairT i x))) (pairT i x)) :
    Γ ⊢[PRAAx] ready (compiled Y (level X)) J H t (pairT i x) :=
  from_catalog Y X W J H i t x e h (Common.succ_le_succ (bounded_name J t _))

#print axioms kept_ready
#print axioms all_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
