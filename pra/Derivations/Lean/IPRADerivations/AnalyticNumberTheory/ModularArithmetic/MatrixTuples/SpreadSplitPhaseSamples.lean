import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseCoordinate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselCount

/-! # Middle rank, upper tail and phase as coordinates on the retained list -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count)
open Simultaneous.Samples (pick subst_pick)
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k f i v a : PTm n}

def phaseRank (p r k f i v a : PTm n) :=
  count keep (assemble p r k f i (phased p r k f v a)) (params p r k f)

def sampleMiddle (p r k f j : PTm n) :=
  middleRank p r k f (pick keep p (dimension r k) f (params p r k f) j)

def sampleSlot (p r k f j : PTm n) :=
  upperSlot p r k f (pick keep p (dimension r k) f (params p r k f) j)

def sampleTail (p r k f j : PTm n) := quo (sampleSlot p r k f j) p

def samplePhase (p r k f j : PTm n) :=
  rankPhase p r k f (pureIndex p r k f (sampleSlot p r k f j))

ipra_subst phaseRank [subst_count,subst_assemble,subst_phased,subst_params]
ipra_subst sampleMiddle [subst_middleRank,subst_pick,subst_params,subst_dimension]
ipra_subst sampleSlot [subst_upperSlot,subst_pick,subst_params,subst_dimension]
ipra_subst sampleTail [subst_sampleSlot,quo,subst_ap2]
ipra_subst samplePhase [subst_rankPhase,subst_pureIndex,subst_sampleSlot]

theorem phase_rank (e : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p k f))
    (hv : Γ ⊢[PRAAx] lt v (tails p r k f)) (ha : Γ ⊢[PRAAx] lt a p) :
    let w := phased p r k f v a
    let j := phaseRank p r k f i v a
    Γ ⊢[PRAAx] lt j (size p r k f) ⋏
      pick keep p (dimension r k) f (params p r k f) j ≐ assemble p r k f i w ⋏
      sampleMiddle p r k f j ≐ i ⋏ sampleTail p r k f j ≐ v ⋏ samplePhase p r k f j ≐ a := by
  intro w j
  have h := phased_spec e hr hf hv ha
  have t := assemble_spec e hk hi h.andE₁
  have a := t.andE₁
  have back : Γ ⊢[PRAAx] pick keep p (dimension r k) f (params p r k f) j ≐ assemble p r k f i w :=
    sel_rank keep a.andE₁ a.andE₂
  have slot : Γ ⊢[PRAAx] sampleSlot p r k f j ≐ w := by
    unfold sampleSlot
    ipra_rw [back] using [subst_upperSlot]
    exact t.andE₂.andE₂
  refine .andI (rank_lt_size keep a.andE₁ a.andE₂) (.andI back (.andI ?_ (.andI ?_ ?_)))
  · unfold sampleMiddle
    ipra_rw [back] using [subst_middleRank]
    exact t.andE₂.andE₁
  · exact (congrAp2 quoF slot (.eqRefl p)).eqTrans h.andE₂.andE₁
  · unfold samplePhase
    ipra_rw [slot] using [subst_rankPhase,subst_pureIndex]
    exact h.andE₂.andE₂

theorem tails_mul (p k : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] tails p r k f*p ≐ pw p (upper r k*f) :=
  (pw_succ p _).eqSymm.eqTrans (congrAp2 powF (Common.pos_of_one_le (upper_pos k hr hf)).eqSymm (.eqRefl _))

#print axioms phase_rank
#print axioms tails_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
