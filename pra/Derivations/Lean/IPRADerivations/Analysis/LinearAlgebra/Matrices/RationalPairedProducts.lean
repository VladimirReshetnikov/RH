import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryError
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalPairedSumBound

/-! # Comparing matrix products two indices at a time -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply subst_multiply)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalDivision (add_rationalEq_congr subtract subst_subtract subtract_congr subtract_rationalEq_congr
  rationalEq_of_eq rationalEq_refl multiply_rationalEq_congr)
open RationalGaussianEmbedding (embed subst_embed embed_congr)
open RationalStarAlgebraTraceForm (matMulSumBody inst2_matMulSumBody matMul_cell_eq_ratSum)

/-- The two consecutive summands at positions `2b` and `2b+1` in a product entry. -/
def pairTerm {n : ℕ} (A B i j b : PTm n) :=
  add (multiply (cell A i (b*two+zero)) (cell B (b*two+zero) j))
    (multiply (cell A i (b*two+one)) (cell B (b*two+one) j))

private theorem pair_as_sum {n : ℕ} {Γ : List (Fm PTm n)} (A B i j b : PTm n) :
    Γ ⊢[PRAAx] pairTerm A B i j b ≐
      add (inst2 matMulSumBody (b*two+zero) (pairT A (pairT B (pairT i j))))
        (inst2 matMulSumBody (b*two+one) (pairT A (pairT B (pairT i j)))) :=
  .eqSymm (add_congr (inst2_matMulSumBody _ _ _ _ _) (inst2_matMulSumBody _ _ _ _ _))

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Extend the inner dimension of a product by one pair. -/
theorem pair_prefix (A B b : PTm n) {i j m k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B m (succ b*two) k) i j)
      (add (cell (matMul A B m (b*two) k) i j) (pairTerm A B i j b)) := by
  have old := matMul_cell_eq_ratSum A B m (b*two) k i j hi hj
  have step := RationalFiniteSum.next_pair (Γ := Γ) matMulSumBody b (pairT A (pairT B (pairT i j)))
  have rhs := add_rationalEq_congr old (rationalEq_of_eq (pair_as_sum A B i j b))
  exact rationalEq_congr (.eqRefl _) (step.eqTrans rhs.eqSymm)
    (matMul_cell_eq_ratSum A B m (succ b*two) k i j hi hj)

/-- The outside dimensions and observed cells can differ. The products
share only the inner dimension, divided into consecutive pairs. -/
theorem paired_products {M : PRAModel} {x : M.V} {m d n k l N i j u v : PTm 1}
    (A B C D c L : PTm 1) (dim : d ≐ two*N ∈ theory M x)
    (hi : lt i m ∈ theory M x) (hj : lt j n ∈ theory M x)
    (hu : lt u k ∈ theory M x) (hv : lt v l ∈ theory M x)
    (pairs : ∀ b, lt b N ∈ theory M x → bounded (embed (subtract
      (multiply c (pairTerm A B i j b)) (pairTerm C D u v b))) L one ∈ theory M x) :
    bounded (embed (subtract (multiply c (cell (matMul A B m d n) i j))
      (cell (matMul C D k d l) u v))) (N*L) one ∈ theory M x := by
  have raw := RationalFiniteSum.paired_bound (M := M) (z := x) matMulSumBody matMulSumBody
    (pairT A (pairT B (pairT i j))) (pairT C (pairT D (pairT u v))) c N L (by
      intro b hb
      ipra_derive [hit := pairs b hb]
      exact bound_congr (embed_congr (subtract_congr
        (multiply_congr (.eqRefl c) (pair_as_sum A B i j b)) (pair_as_sum C D u v b)))
        (.eqRefl _) (.eqRefl _) hit)
  ipra_derive [raw,hi,hj,hu,hv,dim]
  have e := dim.eqTrans (mul_comm _ _)
  ipra_rw [e] using [subst_bounded,subst_embed,subst_subtract,subst_multiply,subst_cell,subst_matMul]
  have a := matMul_cell_eq_ratSum A B m (N*two) n i j hi hj
  have b := matMul_cell_eq_ratSum C D k (N*two) l u v hu hv
  have eq := subtract_rationalEq_congr
    (rationalEq_of_eq (multiply_rationalEq_congr (rationalEq_refl c) a)) b
  exact bound_congr (embed_congr eq.eqSymm) (.eqRefl _) (.eqRefl _) raw

#print axioms pair_prefix
#print axioms paired_products

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
