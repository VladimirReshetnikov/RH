import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeeds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Applying the same linear test to every factor of a marked tensor

If S kills C, then S sees the same image on A and A − C. Taking
tensor powers kills their difference, including when the tensor
has zero factors. The final statement uses the tuple row order. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
  (matSub matMul_sub_right matSub_congr_matEq matSub_zero_right matSub_self)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total args toPower ofPower total_power permutes_power subst_total subst_args)
open RationalPermutationMatrix (matrix mul_inverse subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d C S m : PTm n}

namespace RationalTensorPower

theorem annihilate_aggregate (A f : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul S C m m m) (zeroMat m m) m m) :
    let N := pw m f
    Γ ⊢[PRAAx] matEq (matMul (power S m f) (aggregate A C m f) N N N) (zeroMat N N) N N := by
  intro N
  have e : Γ ⊢[PRAAx] matEq (matMul S (matSub A C m m) m m m) (matMul S A m m m) m m :=
    ipra_chain matEq_trans [matMul_sub_right S A C m m m,
      matSub_congr_matEq (matEq_refl _ _ _) h, matSub_zero_right _ _ _]
  have a := power_mul f (matEq_refl (Γ := Γ) (matMul S A m m m) m m)
  exact ipra_chain matEq_trans [matMul_sub_right (power S m f) _ _ N N N,
    matSub_congr_matEq a (power_mul f e), matSub_self _ _ _]

#print axioms annihilate_aggregate

end RationalTensorPower

namespace RationalProjectedEnergy.Regular

open RationalTensorPower (power aggregate annihilate_aggregate subst_power subst_aggregate)

/-- Undo the row permutation and apply the tensor power of S. -/
def tensorTest (q d f S : PTm n) :=
  let N := total q d f
  matMul (power S (total q d one) f) (matrix ofPower N (args q d f)) N N N

ipra_subst tensorTest [subst_matMul,subst_matrix,subst_args,subst_total,subst_power]

theorem annihilate_tensorSeeds (A f : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : let m := total q d one
         Γ ⊢[PRAAx] matEq (matMul S C m m m) (zeroMat m m) m m) :
    let N := total q d f
    Γ ⊢[PRAAx] matEq (matMul (tensorTest q d f S) (tensorSeeds q d f A C) N N N)
      (zeroMat N N) N N := by
  let m := total q d one
  let N := total q d f
  have p := permutes_power d f hq
  have back := matMul_inverse_pair_left (aggregate A C m f) N (mul_inverse p.andE₂.andE₁ p.andE₂.andE₂.andE₂)
  refine matEq_trans (matMul_replace_right (power S m f) N back) ?_
  ipra_rw [total_power d f hq] using [subst_matEq,subst_matMul,subst_zeroMat]
  exact annihilate_aggregate A f h

#print axioms annihilate_tensorSeeds

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
