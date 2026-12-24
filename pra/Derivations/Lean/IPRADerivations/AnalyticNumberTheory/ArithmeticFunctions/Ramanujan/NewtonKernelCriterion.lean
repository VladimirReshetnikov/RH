import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelCriterion
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelParity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitFactor

/-! # A scalar criterion for nonvanishing of the Newton determinant

It suffices to separate unit-supported weights of the required parity
by the uncorrected Newton sums. The test uses only indices below N.
Specialize it to the columns of the kernel of the inner inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open NewtonWeightedKernel (supported subst_supported kernel subst_kernel)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalIntegralAdjugate (weight)
open RationalKernelColumn (column column_guard zeroColumn zeroColumns subst_zeroColumn)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e X K j : PTm n}

def tests (f : PTm 2) (N e x : PTm n) : Fm PTm n :=
  supported f N x ⋏ .all (lt (var 0) (Syn.shift N) ⟶
    wellFormed (inst2 f (var 0) (Syn.shift x)) ⋏
    (kernel f (Syn.shift N) (Syn.shift e) (var 0) (Syn.shift x) ≐ scalarZero) ⋏
    ((gcd (var 0) (Syn.shift N) ≐ one) ⟶
      inst2 f (monus (Syn.shift N) (var 0)) (Syn.shift x) ≐
        multiply (integerCode (sign (succ (Syn.shift e)))) (inst2 f (var 0) (Syn.shift x))))
ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_supported,subst_wellFormed,
  subst_kernel,subst_scalarZero,↓Gcd.subst_gcd,subst_inst2,subst_multiply,subst_integerCode,subst_sign]

def trivialWeights (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst trivialWeights [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_scalarZero]

def separates (f : PTm 2) (N e : PTm n) : Fm PTm n :=
  .all (tests f (Syn.shift N) (Syn.shift e) (var 0) ⟶
    trivialWeights f (Syn.shift N) (var 0))
ipra_subst separates [Syn.subst_shift,Syn.shift_subst,subst_tests,subst_trivialWeights]

theorem separates_at {f : PTm 2} {x : PTm n} (sep : Γ ⊢[PRAAx] separates f N e)
    (ht : Γ ⊢[PRAAx] tests f N e x) :
    Γ ⊢[PRAAx] trivialWeights f N x := by
  ipra_elim sep at x with [ht] using [separates,subst_tests,subst_trivialWeights]

theorem column_tests (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K)
    (hn : Γ ⊢[PRAAx] le two N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] tests column N e (pairT X j) := by
  refine .andI (column_supported h hj) ?_
  ipra_enter [hi] with [h,hj,hn,he] using [subst_annihilates,subst_pairT]
  refine .andI (column_guard _ _ _) (.andI (all_vanish _ h hj hn he) ?_)
  refine .impI ?_
  ipra_branch ui with [h,hj,hn,hi]
  exact column_parity h hj hn hi ui

theorem zero_of_separates (sep : Γ ⊢[PRAAx] separates column N e)
    (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K)
    (hn : Γ ⊢[PRAAx] le two N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] zeroColumn X N j := by
  simpa only [trivialWeights,zeroColumn,Syn.shift,subst_pairT] using
    separates_at sep (column_tests h hj hn he)

theorem nonzero_of_separates (sep : Γ ⊢[PRAAx] separates column N e)
    (hn : Γ ⊢[PRAAx] le two N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] nonzero (determinant (matrix N e) N) := by
  refine RationalKernelColumn.nonzero_of_kernel_columns ?_
  unfold zeroColumns
  ipra_enter [hj] with [sep,hn,he] using [subst_separates,subst_zeroColumn,
    RationalInnerInverse.subst_kernel,subst_matrix]
  exact zero_of_separates sep (RationalInnerInverse.kernel_zero _ _ _) hj hn he

theorem detFactor_of_separates (sep : Γ ⊢[PRAAx] separates column N e)
    (hn : Γ ⊢[PRAAx] le two N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] detFactor N e ≐ weight (matrix N e) N :=
  (Common.pos_of_one_le (nonzero_of_separates sep hn he)).eqSymm

#print axioms separates_at
#print axioms column_tests
#print axioms zero_of_separates
#print axioms nonzero_of_separates
#print axioms detFactor_of_separates

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
