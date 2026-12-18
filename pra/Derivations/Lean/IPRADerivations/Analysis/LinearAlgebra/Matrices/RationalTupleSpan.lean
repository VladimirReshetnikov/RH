import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry

/-! # The action on the column span of a tuple table

Orthogonal projection onto the span commutes with every left shift.
The assertion works for every coefficient function, without a rank
or normalization test. Any map killing the original table kills this
projector as well. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat matMul_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X B P U m k l : PTm n}

theorem RationalImageProjector.annihilate (pr : Γ ⊢[PRAAx] projects G X B P m k)
    (e : Γ ⊢[PRAAx] matEq (matMul U X l m k) (zeroMat l k) l k) :
    Γ ⊢[PRAAx] matEq (matMul U P l m m) (zeroMat l m) l m :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm pr.andE₂.andE₁))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ e) (matMul_zero_left _ _ _ _)))

namespace RationalTranslatedRank

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args permutation permutes_ranks)
open RationalMetricTraceInequalities (subst_isMetricIsometry)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (commutes_selected selectedRank reader isometries)
open RationalInvariantSubspace (action data selected_action)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (absorbBasis)
open RationalPermutationMatrix (intertwines transpose_intertwines inverse_invariantRect isometry)
open RationalProjectedEnergy (preserves leftAction)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {p d f v : PTm n} {c : PTm 2}

theorem annihilate_part (h : Γ ⊢[PRAAx] matEq
    (matMul U (tupleTable c p d f v) l (total p d f) (total p d f)) (zeroMat l (total p d f)) l (total p d f)) :
    let m := total p d f
    Γ ⊢[PRAAx] matEq (matMul U (part c p d f v) l m m) (zeroMat l m) l m :=
  RationalImageProjector.annihilate (RationalImageProjector.image _ _ (sym _) (pivots _)) h

theorem tuple_isometries (d f : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := total p d f
    Γ ⊢[PRAAx] isometries tupleAction (identityMat m) m m (pairT m (args p d f)) := by
  dsimp only [isometries]
  ipra_enter [hg] with [hp] using [subst_isMetricIsometry,subst_inst2,subst_identityMat,
    subst_total,subst_args,subst_pairT]
  ipra_rw [tuple_action_at] using [subst_isMetricIsometry]
  have a := permutes_ranks hp hg
  exact isometry (.andI a.andE₂.andE₁ (.andI a.andE₁ (.andI a.andE₂.andE₂.andE₂ a.andE₂.andE₂.andE₁)))

theorem preserves_part (c : PTm 2) (d f v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := total p d f
    Γ ⊢[PRAAx] preserves tupleAction (part c p d f v) m m (pairT m (args p d f)) := by
  dsimp only [preserves]
  ipra_enter [hg] with [hp] using [subst_matEq,subst_matMul,subst_inst2,subst_part,
    subst_total,subst_args,subst_pairT]
  ipra_rw [tuple_action_at] using [subst_matEq,subst_matMul]
  have a := permutes_ranks hp hg
  have inv := inverse_invariantRect a a (tuple_invariant c (Syn.shift v) hp hg)
  have b : _ ⊢[PRAAx] RationalPermutationSum.permutes (permutation true) (permutation false) _ _ :=
    .andI a.andE₂.andE₁ (.andI a.andE₁ (.andI a.andE₂.andE₂.andE₂ a.andE₂.andE₂.andE₁))
  exact commutes_selected (intertwines b b inv) (transpose_intertwines b b inv)

theorem part_action (c : PTm 2) (d f v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := total p d f
    let u := args p d f
    let W := tupleTable c p d f v
    let I := identityMat m
    let r := selectedRank I W m m
    let V := absorbBasis I zero W m zero m
    let L := reader I W m m r
    let H := metricGram I V m r
    let y := data V L m r (pairT m u)
    Γ ⊢[PRAAx] symmetric H r ⋏ positivePivots H r ⋏
      isometries (action tupleAction) H m r y ⋏
      leftAction (action tupleAction) (permutation false) (permutation true) m r y u :=
  selected_action _ _ _ (preserves_part c d f v hp) (tuple_action d f hp) (tuple_isometries d f hp)

#print axioms RationalImageProjector.annihilate
#print axioms annihilate_part
#print axioms tuple_isometries
#print axioms preserves_part
#print axioms part_action

end RationalTranslatedRank
end LeanProofs.IPRA.Analysis
