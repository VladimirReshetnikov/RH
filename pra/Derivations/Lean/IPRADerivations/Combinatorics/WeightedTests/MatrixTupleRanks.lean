import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleEnumeration
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeRanks

/-! # Split a simultaneous rank into the ranks at each modulus

The simultaneous enumeration swaps the joint identity to the front,
whereas the factors swap independently. Rank each coordinate of the
decoded pair to account for this difference of order. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g i j : PTm n}

def leftRank (q p d f g : PTm n) := Tuple.index q d f (left p d f (code q p d f g))
def rightRank (q p d f g : PTm n) := Tuple.index p d f (right p d f (code q p d f g))

def pairRank (q p d f i j : PTm n) :=
  index q p d f (join p d f (Tuple.code q d f i) (Tuple.code p d f j))

ipra_subst leftRank [Tuple.subst_index,subst_left,subst_code]
ipra_subst rightRank [Tuple.subst_index,subst_right,subst_code]
ipra_subst pairRank [subst_index,subst_join,Tuple.subst_code]

theorem leftRank_lt (hq : Γ ⊢[PRAAx] le two q) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] lt (leftRank q p d f g) (Tuple.total q d f) :=
  Tuple.index_lt hq (code_valid hg).andE₁

theorem rightRank_lt (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] lt (rightRank q p d f g) (Tuple.total p d f) :=
  Tuple.index_lt hp (code_valid hg).andE₂

theorem pairRank_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] lt (pairRank q p d f i j) (total q p d f) :=
  index_lt hq hp (join_valid (le_trans Common.one_le_two hp) (Tuple.code_valid hi) (Tuple.code_valid hj))

theorem code_leftRank (hq : Γ ⊢[PRAAx] le two q) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] Tuple.code q d f (leftRank q p d f g) ≐ left p d f (code q p d f g) :=
  Tuple.code_index hq (code_valid hg).andE₁

theorem code_rightRank (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] Tuple.code p d f (rightRank q p d f g) ≐ right p d f (code q p d f g) :=
  Tuple.code_index hp (code_valid hg).andE₂

theorem code_pairRank (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] code q p d f (pairRank q p d f i j) ≐
      join p d f (Tuple.code q d f i) (Tuple.code p d f j) :=
  code_index hq hp (join_valid (le_trans Common.one_le_two hp) (Tuple.code_valid hi) (Tuple.code_valid hj))

theorem ranks_pair (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    let v := pairRank q p d f i j
    Γ ⊢[PRAAx] (leftRank q p d f v ≐ i) ⋏ (rightRank q p d f v ≐ j) := by
  intro v
  have e := read_join (Tuple.code q d f i) (le_trans Common.one_le_two hp) (Tuple.code_valid hj).andE₁
  unfold leftRank rightRank v
  ipra_rw [code_pairRank hq hp hi hj,e.andE₁,e.andE₂] using [Tuple.subst_index,subst_left,subst_right]
  exact .andI (Tuple.index_code hi) (Tuple.index_code hj)

theorem pair_ranks (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] pairRank q p d f (leftRank q p d f g) (rightRank q p d f g) ≐ g := by
  unfold pairRank
  ipra_rw [code_leftRank hq hg,code_rightRank hp hg,join_read _ _ _ (le_trans Common.one_le_two hp)]
    using [subst_index,subst_join]
  exact index_code hg

theorem pair_zero (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] pairRank q p d f zero zero ≐ zero := by
  unfold pairRank
  ipra_rw [Tuple.code_zero d f hq,Tuple.code_zero d f hp] using [subst_index,subst_join]
  exact index_origin _ _ _ _

theorem ranks_zero (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] (leftRank q p d f zero ≐ zero) ⋏ (rightRank q p d f zero ≐ zero) := by
  have e := ranks_pair hq hp (Tuple.total_pos d f hq) (Tuple.total_pos d f hp)
  dsimp only at e
  ipra_rw [pair_zero d f hq hp] at e using [subst_leftRank,subst_rightRank]
  exact e

#print axioms ranks_pair
#print axioms pair_ranks
#print axioms ranks_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
