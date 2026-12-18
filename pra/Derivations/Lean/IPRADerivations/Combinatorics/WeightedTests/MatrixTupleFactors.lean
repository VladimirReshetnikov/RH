import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDivision

/-! # Projection to either factor of simultaneous matrix ranks

The coordinate maps preserve both multiplication and left division.
In particular, translating two arguments on both sides preserves
and reflects equality in each projected coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j a b g h : PTm n}

def factorModulus (side : Bool) (q p : PTm n) := if side then p else q
def factorRank (side : Bool) (q p d f i : PTm n) :=
  if side then rightRank q p d f i else leftRank q p d f i

private theorem subst_side {m : ℕ} (σ : Fin n → PTm m) (side : Bool) (x y : PTm n) :
    Syn.subst σ (if side then x else y) = if side then Syn.subst σ x else Syn.subst σ y := by
  cases side <;> rfl

ipra_subst factorModulus [subst_side]
ipra_subst factorRank [subst_side,subst_leftRank,subst_rightRank]

def factor (side : Bool) : PTm 2 :=
  let w := var 1
  factorRank side (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) (var 0)

theorem factor_at (side : Bool) (q p d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor side) i (args q p d f) ≐ factorRank side q p d f i := by
  ipra_eval [factor,args,subst_factorRank]

theorem factor_zero (side : Bool) (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] factorRank side q p d f zero ≐ zero := by
  cases side
  · exact (ranks_zero d f hq hp).andE₁
  · exact (ranks_zero d f hq hp).andE₂

theorem factor_lt (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] lt (factorRank side q p d f i) (Tuple.total (factorModulus side q p) d f) := by
  cases side
  · exact leftRank_lt hq hi
  · exact rightRank_lt hp hi

theorem factor_permutation (side rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let project := factorRank side q p d f
    let u := Tuple.args (factorModulus side q p) d f
    Γ ⊢[PRAAx] project (inst2 (permutation rev) h (pairT g (args q p d f))) ≐
      inst2 (Tuple.permutation rev) (project h) (pairT (project g) u) := by
  have tr := translate_read rev hp (code_valid hg) (code_valid hh)
  dsimp only
  ipra_rw [permutation_at,Tuple.permutation_at] using [subst_factorRank]
  unfold Tuple.move
  cases side
  · change Γ ⊢[PRAAx] Tuple.index q d f (left p d f (code q p d f (move rev q p d f g h))) ≐
      Tuple.index q d f (Tuple.translate rev q d f (Tuple.code q d f (leftRank q p d f g))
        (Tuple.code q d f (leftRank q p d f h)))
    ipra_rw [code_move rev hq hp hg hh,tr.andE₁,code_leftRank hq hg,code_leftRank hq hh]
      using [Tuple.subst_index,Tuple.subst_translate,subst_left]
  · change Γ ⊢[PRAAx] Tuple.index p d f (right p d f (code q p d f (move rev q p d f g h))) ≐
      Tuple.index p d f (Tuple.translate rev p d f (Tuple.code p d f (rightRank q p d f g))
        (Tuple.code p d f (rightRank q p d f h)))
    ipra_rw [code_move rev hq hp hg hh,tr.andE₂,code_rightRank hp hg,code_rightRank hp hh]
      using [Tuple.subst_index,Tuple.subst_translate,subst_right]

private theorem factor_restore (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    let r := inst2 (permutation true) g (pairT i u)
    let v := Tuple.args (factorModulus side q p) d f
    let project := factorRank side q p d f
    Γ ⊢[PRAAx] project i ≐ inst2 (Tuple.permutation false)
      (inst2 (Tuple.permutation true) (project zero) (pairT (project r) v)) (pairT (project g) v) := by
  intro u r v project
  have hr := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hg
  have hz := total_pos d f hq hp
  have h0 := range_at _ _ _ _ (permutes_ranks hq hp hr).andE₂.andE₁ hz
  have restore : Γ ⊢[PRAAx] inst2 (permutation false)
      (inst2 (permutation true) zero (pairT r u)) (pairT g u) ≐ i :=
    (restoreIndex_at r g u).eqSymm.eqTrans
      ((congrInst2 _ (relativeIndex_at i g u).eqSymm (.eqRefl _)).eqTrans (relative_restore hq hp hg hi))
  refine Prf.eqTrans (t := project (inst2 (permutation false)
    (inst2 (permutation true) zero (pairT r u)) (pairT g u))) ?_ ?_
  · unfold project
    ipra_rw [restore] using [subst_factorRank]
  exact (factor_permutation side false hq hp hg h0).eqTrans
    (congrInst2 _ (factor_permutation side true hq hp hr hz) (.eqRefl _))

theorem factor_relative_cancel (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (e : Γ ⊢[PRAAx] factorRank side q p d f (inst2 (permutation true) g (pairT i (args q p d f))) ≐
      factorRank side q p d f (inst2 (permutation true) g (pairT j (args q p d f)))) :
    Γ ⊢[PRAAx] factorRank side q p d f i ≐ factorRank side q p d f j :=
  (factor_restore side hq hp hg hi).eqTrans ((congrInst2 _
    (congrInst2 _ (.eqRefl _) (Common.congrPairT e (.eqRefl _))) (.eqRefl _)).eqTrans
    (factor_restore side hq hp hg hj).eqSymm)

theorem factor_cancel (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (total q p d f))
    (hb : Γ ⊢[PRAAx] lt b (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (e : let u := args q p d f
         let atPoint := fun x => inst2 (permutation true) b (pairT (inst2 (permutation true) a (pairT x u)) u)
         Γ ⊢[PRAAx] factorRank side q p d f (atPoint i) ≐ factorRank side q p d f (atPoint zero)) :
    Γ ⊢[PRAAx] factorRank side q p d f i ≐ zero := by
  have hz := total_pos d f hq hp
  have ia := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ ha
  have za := range_at _ _ _ _ (permutes_ranks hq hp hz).andE₂.andE₁ ha
  exact (factor_relative_cancel side hq hp ha hi hz (factor_relative_cancel side hq hp hb ia za e)).eqTrans
    (factor_zero side d f hq hp)

theorem factor_relative_congr (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (e : Γ ⊢[PRAAx] factorRank side q p d f i ≐ factorRank side q p d f j) :
    let u := args q p d f
    Γ ⊢[PRAAx] factorRank side q p d f (inst2 (permutation true) g (pairT i u)) ≐
      factorRank side q p d f (inst2 (permutation true) g (pairT j u)) :=
  (factor_permutation side true hq hp hi hg).eqTrans
    ((congrInst2 _ (.eqRefl _) (Common.congrPairT e (.eqRefl _))).eqTrans
      (factor_permutation side true hq hp hj hg).eqSymm)

theorem factor_congr (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (total q p d f))
    (hb : Γ ⊢[PRAAx] lt b (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (e : Γ ⊢[PRAAx] factorRank side q p d f i ≐ zero) :
    let u := args q p d f
    let atPoint := fun x => inst2 (permutation true) b (pairT (inst2 (permutation true) a (pairT x u)) u)
    Γ ⊢[PRAAx] factorRank side q p d f (atPoint i) ≐ factorRank side q p d f (atPoint zero) := by
  have hz := total_pos d f hq hp
  have ia := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ ha
  have za := range_at _ _ _ _ (permutes_ranks hq hp hz).andE₂.andE₁ ha
  exact factor_relative_congr side hq hp hb ia za (factor_relative_congr side hq hp ha hi hz
    (e.eqTrans (factor_zero side d f hq hp).eqSymm))

#print axioms factor_permutation
#print axioms factor_congr
#print axioms factor_cancel

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
