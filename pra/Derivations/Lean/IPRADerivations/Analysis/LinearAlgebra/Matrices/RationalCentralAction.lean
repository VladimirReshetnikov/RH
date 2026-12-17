import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumTransport

/-! # Central coefficients give a commuting weighted operator

Conjugation by g permutes the indices and leaves their coefficients
unchanged. Thus the sum commutes with each translation by g, as does
its complementary projection in the moment estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks conjugation conjugation_at
    permutes_conjugation)
open GaussianRationalPermutationSum (inverse_at range_at)
open RationalCyclicAction (commute_congr commute_of_complement flip)
open RationalDivision (rationalEq_symm)
open RationalIndependentColumns (complement subst_complement)
open RationalInvariantSubspace (action_mul)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at subst_weighted subst_data)
open RationalMatrixFamilies (permutedFactors sum_transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c U v : PTm 2} {q p d f m g i w y : PTm n}

namespace Regular

theorem action_conjugation (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) v (total q p d f) m y (args q p d f))
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let j := inst2 conjugation i (pairT g (args q p d f))
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i y) (inst2 U g y) m m m)
      (matMul (inst2 U g y) (inst2 U j y) m m m) m m := by
  intro j
  have hj := range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hi
  have hig := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₁ hg
  have undo := inverse_at _ _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₂.andE₂ hig
  have eq := (congrInst2 (permutation false) (conjugation_at hq hp hg hi)
    (.eqRefl (pairT g (args q p d f)))).eqTrans undo
  exact matEq_trans (matEq_symm (action_mul act hi hg))
    (matEq_trans (matEq_of_eq (congrInst2 U eq.eqSymm (.eqRefl _))) (action_mul act hg hj))

theorem commute_weighted_at (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) v (total q p d f) m y (args q p d f))
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let W := weighted c U (total q p d f) w y m
    Γ ⊢[PRAAx] matEq (matMul W (inst2 U g y) m m m) (matMul (inst2 U g y) W m m m) m m := by
  dsimp only [weighted]
  refine sum_transport (permutes_conjugation hq hp hg) ?_
  unfold permutedFactors
  ipra_enter [hi] with [hq,hp,act,hc,hg] using [subst_total,subst_args,subst_leftAction,
    subst_central,subst_matEq,subst_matMul,subst_inst2,subst_data]
  ipra_rw [weighted_at c U _ _ _ _,weighted_at c U _ _ _ _] using [subst_matEq,subst_matMul]
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_symm (central_conjugation hq hp hc hg hi))
      (action_conjugation hq hp act hg hi)) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem preserves_weighted (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) v (total q p d f) m y (args q p d f))
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w) :
    let N := total q p d f
    Γ ⊢[PRAAx] preserves U (weighted c U N w y m) N m y := by
  dsimp only [preserves]
  ipra_enter [hg] with [hq,hp,act,hc] using [subst_total,subst_args,subst_leftAction,
    subst_central,subst_matEq,subst_matMul,subst_inst2,subst_weighted]
  exact commute_weighted_at hq hp act hc hg

end Regular

theorem preserves_of_complement {P Q N : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (complement P m) Q m m)
    (h : Γ ⊢[PRAAx] preserves U Q N m y) :
    Γ ⊢[PRAAx] preserves U P N m y := by
  unfold preserves
  ipra_enter [hg] with [eq,h] using [subst_preserves,subst_matEq,subst_complement,subst_matMul,
    subst_inst2]
  exact flip (commute_of_complement (commute_congr eq (flip (preserves_at h hg))))

theorem ProjectionData.preserves_of_estimates {D : ProjectionData n} {G H P X s b : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) v (total q p d f) m y (args q p d f))
    (hc : Γ ⊢[PRAAx] Regular.central D.coeff (total q p d f) (args q p d f) D.coeffArg)
    (test : Γ ⊢[PRAAx] D.estimates U G H P X m s b (total q p d f) y) :
    Γ ⊢[PRAAx] preserves U P (total q p d f) m y :=
  preserves_of_complement test.andE₂.andE₁ (Regular.preserves_weighted hq hp act hc)

#print axioms Regular.preserves_weighted
#print axioms ProjectionData.preserves_of_estimates

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
