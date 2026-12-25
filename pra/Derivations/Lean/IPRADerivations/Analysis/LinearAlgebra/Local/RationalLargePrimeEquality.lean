import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixInputHeight
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # Recovering exact rational matrix equality at one large prime

The cutoff uses the computed rectangular difference, so the two
input codes need no shape, integrality or normalization hypotheses.
A nonzero numerator below the prime has valuation zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (table_length)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMatrixInputHeight (height subst_height coordinate_bound)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matEq_of_matSub_zero)
open RationalNonzero (rationalEq_zero_of_not_nonzero)
open RationalPrimeSumFloor (atLeast)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q x A B m r : PTm n}

def differenceHeight (A B m r : PTm n) := height (matSub A B m r) r

ipra_subst differenceHeight {k} [subst_height,subst_matSub]

theorem zero_of_small_numerator (hq : Γ ⊢[PRAAx] prime q)
    (small : Γ ⊢[PRAAx] lt (zabs (numeratorOf x)) q)
    (v : Γ ⊢[PRAAx] atLeast q (ZT.ofNat one) x) :
    Γ ⊢[PRAAx] rationalEq x scalarZero := by
  refine rationalEq_zero_of_not_nonzero (.impI ?_)
  have hz : nonzero x :: Γ ⊢[PRAAx] le one (zabs (numeratorOf x)) := Prf.hyp0
  have z := val_zero_of_not_dvd hq.wk.andE₁ (Common.pos_of_one_le hz)
    (Common.not_dvd_of_lt hz small.wk)
  have high := v.wk.impE hz
  exact lt_irrefl zero _ (le_trans (le_add_right one _)
    (le_congr (.eqRefl _) ((add_zero _).eqTrans z) high))

theorem zero_of_large_prime (hq : Γ ⊢[PRAAx] prime q)
    (len : Γ ⊢[PRAAx] length A ≐ m) (large : Γ ⊢[PRAAx] lt (height A r) q)
    (v : Γ ⊢[PRAAx] bound q A m r (ZT.ofNat one)) :
    Γ ⊢[PRAAx] matEq A (zeroMat m r) m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hq,len,large,v] using [subst_prime,subst_length,subst_height,
    subst_bound,ZT.subst_ofNat,subst_rationalEq,subst_cell,subst_zeroMat]
  ipra_scope [i,j] _ _ shifting [A,r]
  have cap := (coordinate_bound A' r' i j (lt_congr (.eqRefl i) len.eqSymm hi) hj).andE₁
  exact rationalEq_trans (zero_of_small_numerator hq (lt_of_le_of_lt cap large) (cell_bound v hi hj))
    (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)

theorem exact_of_modAt (hq : Γ ⊢[PRAAx] prime q)
    (large : Γ ⊢[PRAAx] lt (differenceHeight A B m r) q)
    (eq : Γ ⊢[PRAAx] modAt q one A B m r) :
    Γ ⊢[PRAAx] matEq A B m r := by
  have len : Γ ⊢[PRAAx] length (matSub A B m r) ≐ m := by
    unfold matSub RationalBlockTriangular.matAdd
    exact table_length _ _ _ _
  exact matEq_of_matSub_zero (zero_of_large_prime hq len large eq)

#print axioms subst_differenceHeight
#print axioms zero_of_small_numerator
#print axioms zero_of_large_prime
#print axioms exact_of_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
