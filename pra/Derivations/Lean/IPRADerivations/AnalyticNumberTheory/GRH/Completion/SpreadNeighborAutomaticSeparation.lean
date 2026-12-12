import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompact

/-! A family of candidates with trace frames can contain duplicates
in any order. Compacting it supplies both the frame hypotheses and
the off-diagonal emptiness used by the finite group computation. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborIsometryList (size subst_size selected)
open SpreadNeighborSeparated (apart subst_apart separated)
open SpreadNeighborAtlas (subst_count)
open SpreadNeighborFiniteGroup (subst_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : Program} {x s t : PTm n}

theorem off_diagonal (h : Γ ⊢[PRAAx] A.level x)
    (hs : Γ ⊢[PRAAx] lt s (A.classesAt x)) (ht : Γ ⊢[PRAAx] lt t (A.classesAt x))
    (ne : Γ ⊢[PRAAx] neg (t ≐ s)) :
    Γ ⊢[PRAAx] size A.forms (inst1 A.params.forms x) (inst1 A.base.size x)
      (inst1 A.params.limit x) (pairT s x) (pairT t x) ≐ zero := by
  let Z := size A.forms (inst1 A.params.forms x) (inst1 A.base.size x) (inst1 A.params.limit x)
    (pairT s x) (pairT t x)
  refine .orE (lt_or_le zero Z) ?_ (le_antisymm Prf.hyp0 (zero_le _))
  have iso := (selected (show lt zero Z :: Γ ⊢[PRAAx] lt zero Z from Prf.hyp0)).andE₂
  have r := realizes h.wk (kept hs).andE₁.wk (kept ht).andE₁.wk (original_isometry iso)
  exact .botE _ (ne.wk.impE (unique h.wk hs.wk ht.wk r).eqSymm)

theorem disjoint (h : Γ ⊢[PRAAx] A.level x) (hs : Γ ⊢[PRAAx] lt s (inst1 A.compact.counts x)) :
    Γ ⊢[PRAAx] apart A.compact.base (inst1 A.params.forms x) (inst1 A.base.size x)
      (inst1 A.params.limit x) x s := by
  ipra_enter [ht,ne] with [h,hs] using [subst_level,subst_size,subst_count,subst_inst1]
  exact off_diagonal h (small hs) (small ht) ne

theorem separation (h : Γ ⊢[PRAAx] A.level x) (hm : Γ ⊢[PRAAx] lt zero (inst1 A.params.forms x)) :
    Γ ⊢[PRAAx] separated A.compact.base A.compact.params (inst1 A.frameRows x)
      (inst1 A.params.forms x) (inst1 A.base.size x) (inst1 A.params.limit x) x := by
  refine .andI (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))) (.andI hm ?_)
  ipra_enter [hs] with [h] using [subst_level,subst_metric,subst_count,subst_apart,subst_inst1]
  exact .andI (checked_at (level_at h) hs).andE₂.andE₁ (disjoint h hs)

theorem compact_frames (h : Γ ⊢[PRAAx] A.frames x) : Γ ⊢[PRAAx] A.compact.frames x := by
  ipra_enter [hi] using [subst_level]
  exact level_at (h.allOpen.wk.impE hi)

#print axioms separation
#print axioms compact_frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
