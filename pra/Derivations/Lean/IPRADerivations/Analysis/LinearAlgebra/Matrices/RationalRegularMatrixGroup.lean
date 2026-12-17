import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularPermutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankAssociativity

/-! # The regular representation of the paired residue group

Use precisely the same ranks for the acting group and for the
arguments of functions. A forward product acts by reading inverse
translates of each argument in succession. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalPermutationSum (copies copies_at copies_permutes copies_compose permutes)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq subst_matEq matMul subst_matMul)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks permutation_compose)
open RationalIndependentColumns (isometries)

variable {q p d f g h : PTm n}

theorem read_product (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let u := args q p d f
    let k := inst2 (permutation false) h (pairT g u)
    let inv := permutation true
    Γ ⊢[PRAAx] RationalPermutationMatrix.composes inv inv inv (total q p d f)
      (pairT g u) (pairT h u) (pairT k u) := by
  dsimp only [RationalPermutationMatrix.composes]
  ipra_enter [hi] with [hq,hp,hg,hh] using [subst_total,subst_args,subst_inst2,subst_pairT]
  exact permutation_compose hq hp hg hh hi

theorem regular_action (m d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] leftAction (action (permutation true)) (permutation false) (permutation true)
      N (m*N) (data m N u) u := by
  dsimp only [leftAction]
  ipra_enter [hg] with [hq,hp] using [subst_leftAt,subst_data,subst_total,subst_args]
  refine .andI (permutes_ranks hq hp hg) ?_
  ipra_enter [hh] with [hq,hp,hg] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT,
    subst_data,subst_total,subst_args]
  exact action_product _ (total_pos _ _ hq hp) (permutes_ranks hq hp hg).andE₂.andE₁
    (read_product hq hp hg hh)

theorem regular_isometries (m d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] isometries (action (permutation true)) (identityMat (m*N))
      N (m*N) (data m N (args q p d f)) := by
  dsimp only [isometries]
  ipra_enter [hg] with [hq,hp] using [subst_isMetricIsometry,subst_inst2,subst_identityMat,
    subst_data,subst_total,subst_args]
  exact action_isometry _ (total_pos _ _ hq hp) (permutes_ranks hq hp hg)

#print axioms read_product
#print axioms regular_action
#print axioms regular_isometries

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
