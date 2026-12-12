import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotRun
import IPRADerivations.Foundations.BoundedInductTactic

/-! A pivot copies one entire column. Following any additional
number of left multiplications gives exactly the same rational
codes as following the original column. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalMatrixProductDeterminant (product_cell)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalGaussianEmbedding (embed_congr)
open TerminalIndexedMatrix (lift subst_lift get lift_product)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lifted (B C m j k : PTm n) (h : Γ ⊢[PRAAx] equal B C m j k)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] equal (lift B m) (lift C m) m j k := by
  unfold equal
  ipra_enter [hi] with [h,hj,hk] using [subst_equal]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (TerminalIndexedColumn.get h hi)).eqTrans (matrix_lookup _ _ _ _ _ hi hk).eqSymm)

theorem left_at (X B C m i j k : PTm n)
    (h : Γ ⊢[PRAAx] equal B C m j k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (product X B m) i j ≐ cell (product X C m) i k := by
  have t := TerminalIndexedColumn.compose_at (lift X m) (lifted B C m j k h hj hk) hi hj hk
  have e := (get (lift_product X B m) hi hj).eqTrans (t.eqTrans (get (lift_product X C m) hi hk).eqSymm)
  refine canonical_equal_of_embedding _ _ ?_ ?_
    ((matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans (e.eqTrans (matrix_lookup _ _ _ _ _ hi hk)))
  · exact RationalArithmetic.guard_congr (product_cell _ _ _ _ _ hi hj)
      (RationalFiniteSum.sum_well_formed _ _ _)
  · exact RationalArithmetic.guard_congr (product_cell _ _ _ _ _ hi hk)
      (RationalFiniteSum.sum_well_formed _ _ _)

private theorem mul_col (X B C m j k : PTm n)
    (h : Γ ⊢[PRAAx] equal B C m j k)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] equal (product X B m) (product X C m) m j k := by
  unfold equal
  ipra_enter [hi] with [hj,hk,h] using [subst_equal]
  exact left_at _ _ _ _ _ _ _ h hi hj hk

theorem follow (X B C m j k l : PTm n)
    (h : Γ ⊢[PRAAx] equal B C m j k)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] equal (walk X B m l) (walk X C m l) m j k := by
  ipra_binduct_upto l using [subst_walk,subst_equal]
  · ipra_rw [TerminalIndexedLattice.start,TerminalIndexedLattice.start]
    exact h
  · ipra_step [ih,_hlt] with [hj,hk] using [subst_walk,subst_equal]
    ipra_rw [TerminalIndexedLattice.advance,TerminalIndexedLattice.advance]
    exact mul_col _ _ _ _ _ _ ih hj hk

theorem peel (X B m l : PTm n) :
    Γ ⊢[PRAAx] walk X (product X B m) m l ≐ walk X B m (succ l) := by
  ipra_induct_upto l (by trivial) using [subst_product,subst_walk]
  · ipra_rw [TerminalIndexedLattice.start,TerminalIndexedLattice.advance,TerminalIndexedLattice.start]
  · ipra_step [ih,_hlt] using [subst_product,subst_walk]
    ipra_scope i sh Δ shifting [X,B,m]
    ipra_rw [TerminalIndexedLattice.advance X' (product X' B' m') m' i,
      TerminalIndexedLattice.advance X' B' m' (succ i), ih]

#print axioms left_at
#print axioms follow
#print axioms peel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
