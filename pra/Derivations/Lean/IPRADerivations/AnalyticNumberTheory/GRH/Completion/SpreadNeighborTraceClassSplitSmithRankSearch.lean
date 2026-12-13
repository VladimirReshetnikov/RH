import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRankArgs

/-! Search the entire interval of Smith ranks at a fixed prime.
The two binary frames and four integral bases stay fixed. The
selection of columns varies with the rank on each side. -/

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank residual)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l : PTm n}

def fixedData (s e p : PTm n) :=
  let b := towerBases s e
  pairT (pairT (pairT p (halfRank s e)) (residual s e))
    (pairT (pairT (frameX s e p) (frameY s e p)) (pairT (pairT b.L b.R) (pairT b.H b.K)))

def rankTest : PTm 2 :=
  let y := sndT (var 1)
  let a := fstT y
  let b := sndT y
  let f := fstT b
  let u := fstT (sndT b)
  let v := sndT (sndT b)
  monus one (rankCount (fstT (fstT a)) (sndT (fstT a)) (sndT a) (fstT f) (sndT f)
    (fstT u) (sndT u) (fstT v) (sndT v) (var 0) (fstT (var 1)))

private theorem evaluate (p W C X Y L R H K k l : PTm n) :
    Γ ⊢[PRAAx] inst2 rankTest k (pairT l (pairT (pairT (pairT p W) C)
      (pairT (pairT X Y) (pairT (pairT L R) (pairT H K))))) ≐
      monus one (rankCount p W C X Y L R H K k l) := by
  let a := pairT (pairT p W) C
  let b := pairT (pairT X Y) (pairT (pairT L R) (pairT H K))
  have y := snd_pair (Γ := Γ) l (pairT a b)
  have u := (congrFst y).eqTrans (fst_pair a b)
  have v := (congrSnd y).eqTrans (snd_pair a b)
  have pw' := (congrFst u).eqTrans (fst_pair (pairT p W) C)
  have xy := (congrFst v).eqTrans (fst_pair (pairT X Y) _)
  have t := (congrSnd v).eqTrans (snd_pair _ _)
  have lr := (congrFst t).eqTrans (fst_pair _ _)
  have hk := (congrSnd t).eqTrans (snd_pair _ _)
  simp only [inst2,rankTest,subst_rankCount,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,one,PTm.subst_succ,PTm.subst_zero,PTm.subst_monus]
  ipra_congr (monus one (rankCount (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)) : PTm 11)
    with [(congrFst pw').eqTrans (fst_pair _ _),(congrSnd pw').eqTrans (snd_pair _ _),
      (congrSnd u).eqTrans (snd_pair _ _),(congrFst xy).eqTrans (fst_pair _ _),
      (congrSnd xy).eqTrans (snd_pair _ _),(congrFst lr).eqTrans (fst_pair _ _),
      (congrSnd lr).eqTrans (snd_pair _ _),(congrFst hk).eqTrans (fst_pair _ _),
      (congrSnd hk).eqTrans (snd_pair _ _),.eqRefl k,fst_pair l (pairT a b)]
      using [subst_rankCount]

theorem rank_test (s e p k l : PTm n) :
    Γ ⊢[PRAAx] inst2 rankTest k (pairT l (fixedData s e p)) ≐
      monus one (isoCount s e p k p l) := by
  rw [← rank_count_eq]
  unfold fixedData
  exact evaluate p (halfRank s e) (residual s e) (frameX s e p) (frameY s e p)
    (towerBases s e).L (towerBases s e).R (towerBases s e).H (towerBases s e).K k l

def firstRank (s e p k : PTm n) :=
  Search.mu rankTest (succ (halfRank s e)) (pairT k (fixedData s e p))

theorem least_rank (s e : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] related s e p k p l) :
    let i := firstRank s e p l
    Γ ⊢[PRAAx] le i (halfRank s e) ⋏ related s e p i p l ⋏ le i k := by
  have r := Search.search_found (f := rankTest) ((rank_test s e p k l).eqTrans a)
    (Common.succ_le_succ hk)
  exact .andI (Common.le_of_lt_succ r.andE₁)
    (.andI ((rank_test s e p (firstRank s e p l) l).eqSymm.eqTrans r.andE₂.andE₁) r.andE₂.andE₂)

#print axioms rank_test
#print axioms least_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
