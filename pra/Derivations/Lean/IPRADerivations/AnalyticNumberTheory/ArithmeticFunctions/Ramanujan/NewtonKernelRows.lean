import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelSupport

/-! # The corrected Newton row equation for a kernel column

For a unit row, every term at a nonunit index vanishes because the
column is supported on the units. This permits using the unpadded
coefficient g at every index in the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalKernelColumn (column column_at entry_zero)
open RationalMatrixAlgebra (matMul_cell_eq_sum)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_recode_right multiply_eq_zero_right rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (integerCode subst_integerCode)
open NewtonWeightedKernel (data subst_data supported supported_at subst_supported)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e X K i j s x : PTm n}

def corrected (f : PTm 2) : PTm 2 :=
  let d : PTm 2 := sndT (var 1)
  let N := fstT (fstT d)
  let a := rem (fstT (var 1) * var 0) N
  multiply (integerCode (g N (sndT (fstT d)) a)) (inst2 f (var 0) (sndT d))

theorem corrected_at (f : PTm 2) (N e s x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (corrected f) i (pairT s (data N e x)) ≐
      multiply (integerCode (g N e (rem (s*i) N))) (inst2 f i x) := by
  ipra_eval [corrected,data,subst_multiply,subst_integerCode,subst_g,rem,subst_inst2]
  exact multiply_congr (.eqRefl _) (congrInst2 f (.eqRefl i) (snd_pair s (pairT (pairT N e) x)).sndE)

def rowSum (f : PTm 2) (N e s x : PTm n) := sum (corrected f) N (pairT s (data N e x))
ipra_subst rowSum [subst_sum,subst_data]

private theorem column_term (e : PTm n) (hs : Γ ⊢[PRAAx] lt s N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) (hi : Γ ⊢[PRAAx] lt i N)
    (supp : Γ ⊢[PRAAx] supported column N (pairT X j)) :
    Γ ⊢[PRAAx] inst2 (corrected column) i (pairT s (data N e (pairT X j))) ≐
      multiply (cell (matrix N e) s i) (cell X i j) := by
  refine (corrected_at column N e s _ i).eqTrans (Prf.eqTrans ?_
    ((multiply_congr (.eqRefl _) (column_at X j i)).eqTrans (multiply_recode_right _ _)))
  ipra_cases eq_or_ne (gcd i N) one as [unit,off] with [hs,us,hi,supp]
  · exact multiply_congr (unit_entry e hs hi us unit).eqSymm (.eqRefl _)
  · have z := rationalEq_of_eq (supported_at supp hi off)
    exact (multiply_eq_zero_right z).eqTrans (multiply_eq_zero_right z).eqSymm

theorem row_zero (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] rowSum column N e s (pairT X j) ≐ scalarZero := by
  have supp := column_supported h hj
  refine Prf.eqTrans (matMul_cell_eq_sum (corrected column) _ hs hj ?_).eqSymm
    (entry_zero h hs hj)
  ipra_enter [hi] with [hs,us,supp] using [subst_supported,subst_inst2,subst_cell,subst_matrix,
    subst_data,subst_multiply,↓Gcd.subst_gcd,subst_pairT]
  exact column_term (Syn.shift e) hs us hi supp

#print axioms corrected_at
#print axioms subst_rowSum
#print axioms row_zero

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
