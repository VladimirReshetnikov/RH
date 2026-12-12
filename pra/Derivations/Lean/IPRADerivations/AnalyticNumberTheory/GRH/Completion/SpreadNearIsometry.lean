import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAmbientProjectionMatrix

/-! One near-isometry hypothesis at the identity translate suffices
for all the subspaces encountered during selection. Quantify over
full column frames, including frames of rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadMatrixTrace (post trace_eq)
open SpreadOrthogonalProjector (projector subst_projector gram subst_gram)
open SpreadRestrictedTranslate (input subst_input)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslatedUnitary (action gram_at)
open SpreadRealTrace (lower subst_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atRank (C d A H k : PTm n) : Fm PTm n :=
  .all ((shape (var 0) (Syn.shift d) (Syn.shift k) ⋏
      (rank (var 0) (Syn.shift d) (Syn.shift k) ≐ Syn.shift k)) ⟶
    lower (Syn.shift C) (projector (var 0) (Syn.shift d) (Syn.shift k))
      (Syn.shift d) (Syn.shift k) (Syn.shift A) (Syn.shift H))

def isometry (C d A H : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift d) ⟶ atRank (Syn.shift C) (Syn.shift d) (Syn.shift A) (Syn.shift H) (var 0))

ipra_subst atRank [Syn.subst_shift,Syn.shift_subst]
ipra_subst isometry [Syn.subst_shift,Syn.shift_subst]

theorem on_frame (C d A H k F : PTm n)
    (iso : Γ ⊢[PRAAx] isometry C d A H) (hk : Γ ⊢[PRAAx] le k d)
    (frame : Γ ⊢[PRAAx] shape F d k ⋏ (rank F d k ≐ k)) :
    Γ ⊢[PRAAx] lower C (projector F d k) d k A H := by
  have h : Γ ⊢[PRAAx] atRank C d A H k := by
    ipra_elim iso at k with [hk] using [isometry,subst_atRank]
  ipra_elim h at F with [frame] using [atRank,subst_lower,subst_projector,subst_shape,subst_rank]

def first (T : PTm 3) (v d y A H : PTm n) :=
  isometry (gram (translate T v d zero y) v d) d A H

ipra_subst first

theorem on_preimage (T : PTm 3) (p inv U : PTm 2) (a v c z f x h g G A H : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hg : Γ ⊢[PRAAx] lt g G)
    (e : Γ ⊢[PRAAx] action T p inv U G v (c*pw (succ z) f) (input a v c z f x))
    (iso : Γ ⊢[PRAAx] first T v (c*pw (succ z) f) (input a v c z f x) A H) :
    let d := c*pw (succ z) f
    let k := size T a v c z f x h g
    let Q := projector (basis T a v c z f x h g) d k
    Γ ⊢[PRAAx] lower (gram (raw T a v c z f x g) v d) Q d k A H := by
  intro d k Q
  have hF := shape_rank T a v c z f x h g hc hz
  have low := on_frame _ _ _ _ _ _ iso (size_bound T a v c z f x h g hc hz) hF
  have moved := trace_eq (post Q d (gram_at T p inv U _ _ _ _ _ e hg))
  unfold lower
  unfold raw
  ipra_rw [moved] using [subst_positive,subst_qsub]
  exact low

#print axioms on_preimage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage
