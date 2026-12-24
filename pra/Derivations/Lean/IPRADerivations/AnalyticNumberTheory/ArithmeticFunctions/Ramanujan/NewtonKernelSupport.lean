import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelDistribution
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumn
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalIndicatorWeight

/-! # Support of columns annihilated by the padded Newton matrix

The nonunit rows are identity rows. In particular, no choice of a
nonzero vector, or enumeration of the unit residues, is needed to
restrict any kernel column to the units. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalKernelColumn (column identity_row)
open RationalMatrixAlgebra (matMul subst_matMul matEq subst_matEq)
open RationalIndicatorWeight (indicator_one indicator_zero)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e X K i j : PTm n}

def annihilates (N e X K : PTm n) :=
  matEq (matMul (matrix N e) X N N K) (zeroMat N K) N K
ipra_subst annihilates [subst_matEq,subst_matMul,subst_matrix,subst_zeroMat]

theorem padding_zero (h : Γ ⊢[PRAAx] annihilates N e X K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K)
    (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one)) :
    Γ ⊢[PRAAx] inst2 column i (pairT X j) ≐ scalarZero := by
  have diag := (padding_entry e hi hi (.orI₁ off)).eqTrans (indicator_one (.eqRefl i))
  refine identity_row h hi hj diag ?_
  ipra_enter [hk,ne] with [hi,off] using [subst_matrix,subst_cell,subst_scalarZero,↓Gcd.subst_gcd]
  exact (padding_entry (Syn.shift e) hi hk (.orI₁ off)).eqTrans (indicator_zero (Order.ne_symm ne))

theorem column_supported (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] NewtonWeightedKernel.supported column N (pairT X j) := by
  unfold NewtonWeightedKernel.supported
  ipra_enter [hi,off] with [h,hj] using [subst_annihilates,↓Gcd.subst_gcd,subst_inst2,
    subst_pairT,subst_scalarZero]
  exact padding_zero h hi hj off

#print axioms subst_annihilates
#print axioms padding_zero
#print axioms column_supported

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
