import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixQuotient

/-! # Regression tests for rewriting products of coded rational and Gaussian matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D E m k r s t : PTm n}

section
open LeanProofs.IPRA.Foundations.Table (table table_lookup)
open RationalRowSpanGaussianEmbedding (matrix)

/- Two constant tables of 1/2 and 2/4 have distinct raw codes on a
nonempty rectangle, but give identical Gaussian embeddings. -/
private def halfCode : PTm n := pairT (pairT one zero) one
private def quartersCode : PTm n := pairT (pairT (succ one) zero) (succ (succ one))

private theorem halves : Γ ⊢[PRAAx] RationalArgmin.rationalEq halfCode quartersCode := by
  unfold RationalArgmin.rationalEq RationalArgmin.left RationalSupMetric.numeratorOf
    RationalSupMetric.denominatorOf halfCode quartersCode
  ipra_pair_simp
  ipra_ring

example (hm : Γ ⊢[PRAAx] lt zero m) (hk : Γ ⊢[PRAAx] lt zero k) : Γ ⊢[PRAAx]
    neg (table (var 2) m k halfCode ≐ table (var 2) m k quartersCode) ⋏
    matrix (table (var 2) m k halfCode) m k ≐ matrix (table (var 2) m k quartersCode) m k := by
  refine .andI ?_ ((matrix_eq_iff _ _ _ _).iffMpr ?_)
  · ipra_enter [h] with [hm,hk]
    have hcodes : _ ⊢[PRAAx] halfCode ≐ quartersCode :=
      (table_lookup (var 2) m k halfCode zero zero hm hk).eqSymm.eqTrans
        ((cell_congr h (.eqRefl _) (.eqRefl _)).eqTrans
          (table_lookup (var 2) m k quartersCode zero zero hm hk))
    have e := (pair_components (pair_components hcodes).andE₁).andE₁
    exact succ_ne_zero (succ_inj e.eqSymm)
  · unfold matEq matEqRow
    ipra_enter [hi,hj] using [halfCode, quartersCode]
    exact rationalEq_of_lookups (table_lookup (var 2) _ _ _ _ _ hi hj)
      (table_lookup (var 2) _ _ _ _ _ hi hj) halves

end

-- The two products have different inner dimensions, one of them zero.
example : Γ ⊢[PRAAx]
    matMul (matMul A B m zero r) C m r s ≐ matMul A (matMul B C zero r s) m zero s := by
  ipra_mat_mul

-- A hypothesis about values suffices for equality of generated products.
example (h : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] matMul (identityMat m) A m m k ≐ matMul B (identityMat k) m k k := by
  fail_if_success ipra_mat_mul
  -- The outer dimensions must match even when the differing factor is a unit.
  fail_if_success
    have _ : Γ ⊢[PRAAx] matMul (identityMat m) A m m k ≐ matMul B (identityMat r) m r r := by
      ipra_mat_mul [h]
  ipra_mat_mul [h]

-- An arbitrary table can contain noncanonical fraction codes and unused tails.
example (h : Γ ⊢[PRAAx] matEq A B m k) : Γ ⊢[PRAAx] matEq A B m k := by
  fail_if_success have _ : Γ ⊢[PRAAx] A ≐ B := by ipra_mat_mul [h]
  fail_if_success have _ : Γ ⊢[PRAAx] A ≐ B := by ipra_mat_expr [h]
  ipra_mat_mul [h]

-- Cancelling a unit against a raw endpoint proves only entrywise agreement.
example : Γ ⊢[PRAAx] matEq (matMul (identityMat m) A m m k) A m k := by
  fail_if_success have _ : Γ ⊢[PRAAx] matMul (identityMat m) A m m k ≐ A := by ipra_mat_mul
  ipra_mat_mul

-- The three dimensions can be different.
example : Γ ⊢[PRAAx] matEq
    (matMul (matMul (identityMat m) A m m k) (matMul B (identityMat r) k r r) m k r)
    (matMul A B m k r) m r := by
  ipra_mat_mul

-- Neither the prefix nor the suffix is part of the given equation.
example (h : Γ ⊢[PRAAx] matEq D (matMul B C k r s) k s) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul A B m k r) (matMul C E r s t) m r t)
      (matMul A (matMul D E k s t) m k t) m t := by
  fail_if_success ipra_mat_mul
  ipra_mat_mul [matEq_symm h]

-- Multiplication need not commute, even when both factors are square.
example (_reverse : Γ ⊢[PRAAx] matEq (matMul B A m m m) C m m)
    (h' : Γ ⊢[PRAAx] matEq (matMul A B m m m) C m m) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B D m m k) m m k) (matMul C D m m k) m k := by
  fail_if_success ipra_mat_mul [_reverse]
  ipra_mat_mul [h']

-- The induction goal can spell out a dimension abbreviated in the product.
example (h : Γ ⊢[PRAAx] matEq (matMul A B m k r) C m r) :
    Γ ⊢[PRAAx] matEq (matMul A B m k r) C m r := by
  let rows := m
  let cols := r
  change Γ ⊢[PRAAx] matEq (matMul A B rows k cols) C m r
  ipra_mat_mul [h]

-- The same code used at different dimensions is a different matrix.
example (_other : Γ ⊢[PRAAx] matEq A B m r) (h' : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] matEq A B m k := by
  fail_if_success ipra_mat_mul [_other]
  ipra_mat_mul [h']

open RationalMatrixTraceAndProjectors (matTrace)

-- A cyclic cut can change the size of the square matrix under the trace.
example :
    Γ ⊢[PRAAx] matTrace (matMul (matMul A B m k r) C m r m) m ≐
      matTrace (matMul C (matMul A B m k r) r m r) r := by
  ipra_mat_trace

-- The two adjacent factors are separated by the original cut.
example (h : Γ ⊢[PRAAx] matEq (matMul C A r m k) D r k) :
    Γ ⊢[PRAAx] matTrace (matMul A (matMul B C k r m) m k m) m ≐
      matTrace (matMul B D k r k) k := by
  fail_if_success ipra_mat_trace
  ipra_mat_trace [h]

-- A transposition of just the last two factors need not preserve trace.
example (h : Γ ⊢[PRAAx] matEq (matMul B C m m m) (matMul C B m m m) m m) :
    Γ ⊢[PRAAx] matTrace (matMul A (matMul B C m m m) m m m) m ≐
      matTrace (matMul A (matMul C B m m m) m m m) m := by
  fail_if_success ipra_mat_trace
  ipra_mat_trace [h]

open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd matNeg)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scalarMat scaleMat)

-- The context is a list expression, with no local variable of that type.
example (φ : Fm PTm n) :
    φ :: Γ ⊢[PRAAx] matEq (matMul (transpose (transpose A m k) k m) B m k r)
      (matMul A B m k r) m r := by
  ipra_mat_mul [RationalMatrixTranspose.transpose_transpose A m k]

-- The local context can also be introduced inside the proof.
example (φ : Fm PTm n) : let Δ := φ :: Γ
    Δ ⊢[PRAAx] matEq (transpose (transpose A m k) k m) A m k := by
  intro Δ
  ipra_mat_mul [RationalMatrixTranspose.transpose_transpose A m k]

-- Reverse the order of two distinct rectangular factors by transposing the hypothesis.
example (_other : Γ ⊢[PRAAx] matEq (matMul A C m k r) (zeroMat m r) m r)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m k r) (zeroMat m r) m r) :
    Γ ⊢[PRAAx] matEq (matMul (transpose B k r) (transpose A m k) r k m) (zeroMat r m) r m := by
  fail_if_success ipra_mat_expr [transpose_congr_matEq _other]
  ipra_mat_expr [transpose_congr_matEq h]

-- The additive group may rearrange terms, never factors within a product.
example : Γ ⊢[PRAAx] matEq
    (matSub (matMul (matAdd A B m k) C m k r) (matMul A C m k r) m r)
    (matMul B C m k r) m r := by
  ipra_mat_expr

example (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (matMul B A m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matAdd A B m m) (matSub A B m m) m m m)
      (matSub (matMul A A m m m) (matMul B B m m m) m m) m m := by
  fail_if_success ipra_mat_expr
  ipra_mat_expr [h]

example : Γ ⊢[PRAAx] matEq (transpose (matAdd (matNeg A m k) (matSub A B m k) m k) m k)
    (matNeg (transpose B m k) k m) k m := by
  ipra_mat_expr

-- Scalar multiplication passes between rectangular factors, even under transpose.
example (c : PTm n) : Γ ⊢[PRAAx] matEq
    (transpose (matMul (scaleMat c A m k) B m k r) m r)
    (matMul (scaleMat c (transpose B k r) r k) (transpose A m k) r k m) r m := by
  ipra_mat_expr

-- A negative replacement has to pass through the preceding factor.
example (X : PTm n) (h : Γ ⊢[PRAAx] matEq (matMul B C k r s) (matNeg X k s) k s) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B m k r) C m r s)
      (matNeg (matMul A X m k s) m s) m s := by
  fail_if_success ipra_mat_expr
  ipra_mat_expr [h]

-- A scalar identity can emerge in the middle of a product after rewriting.
example (c : PTm n) (h : Γ ⊢[PRAAx] matEq (matMul B C k r k) (scalarMat c k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B m k r) (matMul C D r k s) m r s)
      (scaleMat c (matMul A D m k s) m s) m s := by
  fail_if_success ipra_mat_expr
  ipra_mat_expr [h]

example (c : PTm n) : Γ ⊢[PRAAx] matEq
    (scaleMat c (matSub A (matAdd A B m k) m k) m k) (matNeg (scaleMat c B m k) m k) m k := by
  ipra_mat_expr

-- The output shape suffices for equality of product codes, even for r ≠ k.
example (c : PTm n) (h : Γ ⊢[PRAAx] matEq (matMul B C k r k) (scalarMat c k) k k) :
    Γ ⊢[PRAAx] matMul (matMul A B m k r) (matMul C D r k s) m r s ≐
      matMul (scaleMat c A m k) D m k s := by
  fail_if_success ipra_mat_expr
  ipra_mat_expr [h]

-- A split injection is killed by the complementary projector.
example (h : Γ ⊢[PRAAx] matEq (matMul B A k m k) (identityMat k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matSub (identityMat m) (matMul A B m k m) m m) A m m k)
      (zeroMat m k) m k := by
  fail_if_success ipra_mat_expr
  ipra_mat_expr [h]

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (canonicalCells matId)
open SpreadMatrixTrace (same)

-- A product is canonical, so the intermediate codes need no hypotheses.
example (h : Γ ⊢[PRAAx] same (rightMap B C k r k) (matId k) k k) :
    Γ ⊢[PRAAx] same
      (rightMap (rightMap A B m k r) (rightMap C D r k s) m r s)
      (rightMap A D m k s) m s := by
  ipra_gauss_mat_mul [h]

example (h : Γ ⊢[PRAAx] same (rightMap B C k r k) (matId k) k k) :
    Γ ⊢[PRAAx] rightMap (rightMap A B m k r) (rightMap C D r k s) m r s ≐
      rightMap A D m k s := by
  fail_if_success ipra_gauss_mat_mul
  ipra_gauss_mat_mul [h]

-- The unit law on raw Gaussian entries needs a canonical endpoint.
example : (Γ ⊢[PRAAx] canonicalCells A m k) →
    (Γ ⊢[PRAAx] same (rightMap A (matId k) m k k) A m k) := by
  intro hA
  -- Canonical cells alone say nothing about extra rows or columns.
  fail_if_success
    have _ : Γ ⊢[PRAAx] rightMap A (matId k) m k k ≐ A := by ipra_gauss_mat_mul
  fail_if_success
    clear hA
    ipra_gauss_mat_mul
  ipra_gauss_mat_mul

end LeanProofs.IPRA.Analysis
