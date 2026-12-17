import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolutionKernel
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # Convolution of class functions on matrix ranks

Reindexing by a relative group element commutes a class function past
any coefficient family. Reindexing by conjugation then proves that the
convolution of two class functions is again a class function. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks relativeIndex_at permutes_relative
    conjugation conjugation_relative permutes_conjugation conjugation_product conjugation_difference)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (subst_multiply)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm multiply_rationalEq_congr
  rationalEq_refl)
open RationalMatrixAlgebra (matEq matEqRow matMul subst_matMul)
open RationalPermutationSum (reindexes sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c e : PTm 2} {q p d f i j g w z : PTm n}

theorem central_conjugation (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 conjugation i (pairT g u)) w) (inst2 c i w) := by
  intro u
  have bound := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hg
  refine rationalEq_trans (rationalEq_of_eq ?_) (central_coefficient hq hp hc hi hg)
  exact (congrInst2 c (conjugation_relative i g u) (.eqRefl w)).eqTrans
    (centralKernel_at c u w bound hg).eqSymm

theorem convolution_commutes (e : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (convolution (permutation true) c e) g (convolutionData N u w z) ≐
      inst2 (convolution (permutation true) e c) g (convolutionData N u z w) := by
  intro N u
  refine Prf.eqSymm ((convolution_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (convolution_at _ _ _ _ _ _ _ _).eqSymm))
  refine sum_eq (permutes_relative hq hp hg) ?_
  unfold reindexes
  ipra_enter [hi] with [hq,hp,hg,hc] using [N,u,subst_inst2,subst_total,subst_args,subst_central]
  have eq := central_conjugation hq hp hc hg hi
  ipra_rw [conjugation_relative] at eq using [subst_rationalEq,subst_inst2]
  ipra_rw [relativeIndex_at] using [subst_inst2]
  refine (convolutionTerm_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (convolutionTerm_at _ _ _ _ _ _ _ _).eqSymm)
  exact (multiply_commutative _ _).eqTrans (multiply_rationalEq_congr eq (rationalEq_refl _))

theorem convolution_conjugation (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (he : Γ ⊢[PRAAx] central e (total q p d f) (args q p d f) z)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    let value := fun x => inst2 (convolution (permutation true) c e) x
      (convolutionData (total q p d f) u w z)
    Γ ⊢[PRAAx] value (inst2 conjugation j (pairT g u)) ≐ value j := by
  dsimp only
  refine (convolution_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (convolution_at _ _ _ _ _ _ _ _).eqSymm)
  refine sum_eq (permutes_conjugation hq hp hg) ?_
  unfold reindexes
  ipra_enter [hi] with [hq,hp,hg,hj,hc,he] using [subst_inst2,subst_total,subst_args,subst_central]
  refine (convolutionTerm_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (convolutionTerm_at _ _ _ _ _ _ _ _).eqSymm)
  have ij := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hj
  ipra_rw [conjugation_difference hq hp hg hi hj] using [subst_multiply,subst_inst2]
  exact multiply_rationalEq_congr (central_conjugation hq hp hc hg hi)
    (central_conjugation hq hp he hg ij)

theorem central_convolution (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (he : Γ ⊢[PRAAx] central e (total q p d f) (args q p d f) z) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] central (convolution (permutation true) c e) N u (convolutionData N u w z) := by
  dsimp only [central,centralRow]
  ipra_enter [hi,hj] with [hq,hp,hc,he] using [subst_inst2,subst_rationalEq,subst_total,
    subst_args,subst_central,subst_convolutionData]
  have ij := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₁ hj
  exact rationalEq_of_eq ((convolution_conjugation hq hp hc he hi ij).eqSymm.eqTrans
    (congrInst2 _ (conjugation_product hq hp hi hj) (.eqRefl _)))

theorem kernel_commutes (e : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w) :
    let N := total q p d f
    let u := args q p d f
    let A := centralKernel c N u w
    let B := centralKernel e N u z
    Γ ⊢[PRAAx] matEq (matMul A B N N N) (matMul B A N N N) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp,hc] using [subst_total,subst_args,subst_central,subst_centralKernel,
    subst_matMul,subst_cell,subst_rationalEq]
  have ij := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hj
  exact rationalEq_trans (kernel_product_at c e _ _ hq hp hi hj)
    (rationalEq_trans (rationalEq_of_eq (convolution_commutes e _ hq hp hc ij))
      (rationalEq_symm (kernel_product_at e c _ _ hq hp hi hj)))

#print axioms central_conjugation
#print axioms convolution_commutes
#print axioms central_convolution
#print axioms kernel_commutes

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
