import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularPermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePermutation

/-! # Pass from copies of the regular action to its right tensor product -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args permutation permutes_ranks total_pos subst_total subst_args)
open GaussianRationalPermutationSum (boundedRange)
open RationalPermutationMatrix (matrix subst_matrix shuffle subst_shuffle shuffle_copies)
open RationalKroneckerProduct (subst_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p m N : PTm n}

def pointAction (P : PTm 2) : PTm 2 := matrix P (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem pointAction_at (P : PTm 2) (N w g : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointAction P) g (pairT N w) ≐ matrix P N (pairT g w) := by
  ipra_eval [pointAction,subst_matrix]

theorem interleave_action {P : PTm 2} {w g : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] boundedRange P N (pairT g w)) :
    let J := shuffle N m
    let A := inst2 (action P) g (data m N w)
    let B := inst2 (repeatAction (pointAction P)) g (repeatData N m (pairT N w))
    Γ ⊢[PRAAx] matEq (matMul J A (N*m) (m*N) (m*N)) (matMul B J (N*m) (N*m) (m*N)) (N*m) (m*N) := by
  dsimp only
  ipra_rw [eval_action,repeatAction_at,pointAction_at] using [subst_matEq,subst_matMul,subst_matKron]
  exact shuffle_copies hn hm h

theorem interleave_regular (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) :
    let N := total q p d f
    let w := args q p d f
    let P := permutation true
    Γ ⊢[PRAAx] intertwines (action P) (repeatAction (pointAction P)) (shuffle N m) N
      (N*m) (m*N) (data m N w) (repeatData N m (pairT N w)) := by
  dsimp only [intertwines]
  ipra_enter [hg] with [hq,hp,hm] using [subst_matEq,subst_matMul,subst_inst2,subst_total,
    subst_args,subst_shuffle,subst_data,subst_repeatData]
  exact interleave_action (total_pos _ _ hq hp) hm (permutes_ranks hq hp hg).andE₂.andE₁

#print axioms interleave_action
#print axioms interleave_regular

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
