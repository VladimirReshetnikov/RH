import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseLabels

/-! # Reindex the simultaneous sample by the two sets of phase labels -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.Labels

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field)
open Simultaneous (factorRank ranks_pair pairRank subst_pairRank)
open Simultaneous.Samples (locate_at subst_pick)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n} {y : Labels n}

def rank (y : Labels n) (q p r k f : PTm n) :=
  phaseRank q r k f y.i y.u y.a * size p r k f + phaseRank p r k f y.j y.v y.b

def restore (q p r k f t : PTm n) :=
  let x := quo t (size p r k f)
  let z := rem t (size p r k f)
  let y : Labels n := ⟨sampleMiddle q r k f x,sampleMiddle p r k f z,
    sampleTail q r k f x,sampleTail p r k f z,samplePhase q r k f x,samplePhase p r k f z⟩
  y.index q p r k f

def forward (q p r k f x : PTm n) := (read q p r k f x).rank q p r k f

ipra_subst restore [index,subst_size,subst_sampleMiddle,subst_sampleTail,subst_samplePhase,
  Tuple.subst_total,subst_repeats,subst_tails,quo,rem,subst_ap2]
ipra_subst forward [read,rank,subst_size,subst_phaseRank,Tuple.subst_total,subst_repeats,
  subst_tails,quo,rem,subst_ap2]

variable (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)

include hq hp hr hk hf

theorem rank_spec (h : Valid Γ q p r k f y) :
    let t := y.rank q p r k f
    Γ ⊢[PRAAx] lt t (size q r k f * size p r k f) ⋏ restore q p r k f t ≐ y.index q p r k f := by
  have a := phase_rank hq hr hk hf h.hi h.hu h.ha
  have b := phase_rank hp hr hk hf h.hj h.hv h.hb
  have qr := BlockSum.qr_block (i := phaseRank q r k f y.i y.u y.a)
    (Common.pos_of_one_le (size_pos r k f hp.andE₁)) b.andE₁
  refine .andI (Order.mul_add_lt_mul a.andE₁ b.andE₁) ?_
  ipra_rcases a.andE₂.andE₂ as ⟨i,u,c⟩
  ipra_rcases b.andE₂.andE₂ as ⟨j,v,d⟩
  dsimp only [restore,index,rank]
  ipra_rw [qr.andE₁,qr.andE₂,i,j,u,v,c,d] using [subst_sampleMiddle,subst_sampleTail,subst_samplePhase]

theorem rank_factors (h : Valid Γ q p r k f y) :
    let t := inst2 locate (y.rank q p r k f) (data q p r k f)
    let d := dimension r k
    Γ ⊢[PRAAx] factorRank false q p d f t ≐ assemble q r k f y.i (phased q r k f y.u y.a) ⋏
      factorRank true q p d f t ≐ assemble p r k f y.j (phased p r k f y.v y.b) := by
  intro t d
  have a := phase_rank hq hr hk hf h.hi h.hu h.ha
  have b := phase_rank hp hr hk hf h.hj h.hv h.hb
  have qr := BlockSum.qr_block (i := phaseRank q r k f y.i y.u y.a)
    (Common.pos_of_one_le (size_pos r k f hp.andE₁)) b.andE₁
  have l := (assemble_spec hq hk h.hi (phased_spec hq hr hf h.hu h.ha).andE₁).andE₁
  have s := (assemble_spec hp hk h.hj (phased_spec hp hr hf h.hv h.hb).andE₁).andE₁
  have e : Γ ⊢[PRAAx] t ≐ pairRank q p d f (assemble q r k f y.i (phased q r k f y.u y.a))
      (assemble p r k f y.j (phased p r k f y.v y.b)) := by
    refine (locate_at keep q p d f (params q r k f) (params p r k f) _).eqTrans ?_
    dsimp only [d,rank,size] at qr ⊢
    ipra_rw [qr.andE₁,qr.andE₂,a.andE₂.andE₁,b.andE₂.andE₁] using [subst_pick,subst_pairRank]
  ipra_rw [e] using [Simultaneous.subst_factorRank]
  exact ranks_pair hq.andE₁ hp.andE₁ l.andE₁ s.andE₁

#print axioms rank_spec
#print axioms rank_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.Labels
