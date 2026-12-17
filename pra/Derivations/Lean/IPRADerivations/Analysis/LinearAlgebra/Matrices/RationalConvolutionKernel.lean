import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Multiplication of kernels by convolution

In the (i,j) entry of the product, write the summation index as i t.
The relative indices in the two factors become t and t⁻¹(i⁻¹j).
This argument works for arbitrary coefficients on a noncommutative group. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks permutation_compose)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (matEq matEqRow matMul subst_matMul)
open RationalPermutationSum (reindexes sum_eq)
open RationalStarAlgebraTraceForm (inst2_matMulSumBody matMul_cell_eq_ratSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j : PTm n}

theorem kernel_product_at (c e : PTm 2) (w z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] rationalEq (cell (matMul (centralKernel c N u w) (centralKernel e N u z) N N N) i j)
      (inst2 (convolution (permutation true) c e) (inst2 (permutation true) j (pairT i u))
        (convolutionData N u w z)) := by
  intro N u
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj) (rationalEq_of_eq ?_)
  refine Prf.eqTrans ?_ (convolution_at _ _ _ _ _ _ _ _).eqSymm
  refine sum_eq (permutes_ranks hq hp hi) ?_
  unfold reindexes
  ipra_enter [ht] with [hq,hp,hi,hj] using [N,u,subst_inst2,subst_total,subst_args,subst_centralKernel]
  have shift := permutes_ranks hq hp hi
  have bound := range_at _ _ _ _ shift.andE₁ ht
  have undo := inverse_at _ _ _ _ _ shift.andE₂.andE₂.andE₁ ht
  refine (inst2_matMulSumBody _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (convolutionTerm_at _ _ _ _ _ _ _ _).eqSymm)
  exact multiply_congr
    ((centralKernel_at c _ _ hi bound).eqTrans (congrInst2 c undo (.eqRefl _)))
    ((centralKernel_at e _ _ bound hj).eqTrans
      (congrInst2 e (permutation_compose hq hp hi ht hj) (.eqRefl _)))

theorem kernel_product (c e : PTm 2) (d f w z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matEq (matMul (centralKernel c N u w) (centralKernel e N u z) N N N)
      (centralKernel (convolution (permutation true) c e) N u (convolutionData N u w z)) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp] using [subst_total,subst_args,subst_rationalEq,subst_cell,
    subst_matMul,subst_centralKernel,subst_convolutionData]
  exact rationalEq_trans (kernel_product_at c e _ _ hq hp hi hj)
    (rationalEq_of_eq (centralKernel_at _ _ _ hi hj).eqSymm)

#print axioms kernel_product

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
