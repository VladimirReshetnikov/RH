import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalBlockPermutation

/-! # Permutation action on a list of functions

An input index consists of a copy number and an argument of a
function. Each copy reads from the same inverse permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalPermutationSum (copies copies_at copies_permutes copies_compose permutes)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq subst_matEq matMul subst_matMul)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalPermutationSum (boundedRange subst_boundedRange)
open RationalPermutationMatrix (matrix subst_matrix composes subst_composes composes_at)

variable {p q : PTm 2} {N w g h k : PTm n}

def data (m N w : PTm n) := pairT m (pairT N w)
ipra_subst data [subst_pairT]

def action (p : PTm 2) : PTm 2 :=
  let m := fstT (var 1)
  let N := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  matrix (copies p) (m*N) (pairT N (pairT (var 0) w))

theorem eval_action (p : PTm 2) (m N w g : PTm n) :
    Γ ⊢[PRAAx] inst2 (action p) g (data m N w) ≐
      matrix (copies p) (m*N) (pairT N (pairT g w)) := by
  ipra_eval [action,data,subst_matrix]

theorem action_isometry (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (perm : Γ ⊢[PRAAx] permutes p q N (pairT g w)) :
    Γ ⊢[PRAAx] isMetricIsometry (identityMat (m*N)) (inst2 (action q) g (data m N w)) (m*N) := by
  ipra_rw [eval_action] using [subst_isMetricIsometry]
  have both := copies_permutes m pos perm
  exact RationalPermutationMatrix.isometry (.andI both.andE₂.andE₁
    (.andI both.andE₁ (.andI both.andE₂.andE₂.andE₂ both.andE₂.andE₂.andE₁)))

theorem copies_product (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N (pairT g w))
    (e : Γ ⊢[PRAAx] composes p p p N (pairT g w) (pairT h w) (pairT k w)) :
    Γ ⊢[PRAAx] composes (copies p) (copies p) (copies p) (m*N)
      (pairT N (pairT g w)) (pairT N (pairT h w)) (pairT N (pairT k w)) := by
  unfold composes
  ipra_enter [_hi] with [pos,range,e] using [subst_boundedRange,subst_composes,subst_inst2,subst_pairT]
  have hr := (div_mod_at (x := var 0) (Common.pos_of_one_le pos)).andE₂
  exact (copies_at _ _ _ _).eqTrans ((congrAdd (.eqRefl _) (composes_at e hr)).eqTrans
    (copies_compose _ _ _ pos range).eqSymm)

theorem action_product (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N (pairT g w))
    (e : Γ ⊢[PRAAx] composes p p p N (pairT g w) (pairT h w) (pairT k w)) :
    let U := fun x => inst2 (action p) x (data m N w)
    Γ ⊢[PRAAx] matEq (U k) (matMul (U g) (U h) (m*N) (m*N) (m*N)) (m*N) (m*N) := by
  dsimp only
  ipra_rw* [eval_action] using [subst_matEq,subst_matMul]
  exact RationalPermutationMatrix.product (RationalPermutationSum.copies_range m pos range)
    (copies_product m pos range e)

#print axioms eval_action
#print axioms action_isometry
#print axioms action_product

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
