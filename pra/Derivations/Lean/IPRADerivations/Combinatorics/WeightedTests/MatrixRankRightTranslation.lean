import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin
import IPRADerivations.Foundations.BoundedInverse

/-! # Right translation of simultaneous matrix ranks

For fixed g, multiplication on the right by g permutes the retained
ranks. The inverse multiplies by the rank obtained by translating the
identity on the left by g⁻¹. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange inverseLaw)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes)
open LeanProofs.IPRA.Foundations.BoundedInverse (bounded_right_of_left_inv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i g : PTm n}

def rightIndex (rev : Bool) : PTm 2 :=
  let g := fstT (var 1)
  let w := sndT (var 1)
  let q := fstT (fstT w)
  let p := sndT (fstT w)
  let d := fstT (sndT w)
  let f := sndT (sndT w)
  move false q p d f (var 0) (if rev then move true q p d f g zero else g)

theorem rightIndex_at (q p d f i g : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightIndex false) i (pairT g (args q p d f)) ≐ move false q p d f i g := by
  ipra_eval [rightIndex,args,subst_move]

theorem rightIndex_back (q p d f i g : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightIndex true) i (pairT g (args q p d f)) ≐
      move false q p d f i (move true q p d f g zero) := by
  ipra_eval [rightIndex,args,subst_move]

theorem right_restore (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let z := pairT g (args q p d f)
    Γ ⊢[PRAAx] inst2 (rightIndex true) (inst2 (rightIndex false) i z) z ≐ i := by
  intro z
  have pos : Γ ⊢[PRAAx] lt zero (total q p d f) := total_pos d f hq hp
  refine (congrInst2 _ (rightIndex_at q p d f i g) (.eqRefl z)).eqTrans
    ((rightIndex_back _ _ _ _ _ _).eqTrans ?_)
  exact (move_assoc hq hp hi hg (move_lt true hq hp hg pos)).eqTrans
    ((move_congr false q p d f i (undo_move true hq hp hg pos)).eqTrans (move_zero hq hp hi))

theorem permutes_right (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] permutes (rightIndex false) (rightIndex true) (total q p d f)
      (pairT g (args q p d f)) := by
  have range : Γ ⊢[PRAAx] boundedRange (rightIndex false) (total q p d f)
      (pairT g (args q p d f)) := by
    unfold boundedRange
    ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2,subst_pairT]
    exact lt_congr (rightIndex_at _ _ _ _ _ _).eqSymm (.eqRefl _) (move_lt false hq hp hi hg)
  have left : Γ ⊢[PRAAx] inverseLaw (rightIndex false) (rightIndex true) (total q p d f)
      (pairT g (args q p d f)) := by
    unfold inverseLaw
    ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2,subst_pairT]
    exact right_restore hq hp hg hi
  let z := pairT g (args q p d f)
  have back := bounded_right_of_left_inv (rightIndex false) (rightIndex true)
    (total q p d f) z z range left
  exact .andI range (.andI back.andE₁ (.andI left back.andE₂))

#print axioms rightIndex_at
#print axioms rightIndex_back
#print axioms right_restore
#print axioms permutes_right

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
