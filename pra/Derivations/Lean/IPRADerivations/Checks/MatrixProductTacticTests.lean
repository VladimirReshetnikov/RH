import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixQuotient

/-! # Regression tests for rewriting products of coded rational and Gaussian matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D E m k r s t : PTm n}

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
open RationalBlockTriangular (zeroMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub)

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

-- The unit law on raw Gaussian entries needs a canonical endpoint.
example : (Γ ⊢[PRAAx] canonicalCells A m k) →
    (Γ ⊢[PRAAx] same (rightMap A (matId k) m k k) A m k) := by
  intro hA
  fail_if_success
    clear hA
    ipra_gauss_mat_mul
  ipra_gauss_mat_mul

end LeanProofs.IPRA.Analysis
