import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotScalar

/-! Only the m coefficients of the remainder are needed at each
exponent. The integral monic recurrence controls all m columns. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed embed_multiply embed_congr embed_zero embed_canonical)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul symm trans compose refl lift_product subst_lift subst_same)
open TerminalIndexedRatio (clock subst_clock)
open TerminalLatticeSpan (generated subst_generated all_agree)
open TerminalLocalDiagonal (diagonal subst_diagonal)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry subst_multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalMatrixProductDeterminant (product_cell)
open TerminalLocalRemainder (iterate shape subst_iterate)
open TerminalLocalCompanion (rows subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transfer (p A B F R m : PTm n)
    (h : Γ ⊢[PRAAx] same (lift (product A B m) m) (lift (multiplicationMatrix F R m) m) m)
    (a : Γ ⊢[PRAAx] integralMatrix p (multiplicationMatrix F R m) m) :
    Γ ⊢[PRAAx] integralMatrix p (product A B m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [a,h] using [subst_integralMatrix,subst_same,subst_lift,subst_multiplicationMatrix]
  ipra_scope [i,j] sh Δ shifting [F,R,m]
  have g := TerminalIndexedMatrix.read h hi hj
  exact TerminalLocalCoefficient.transfer _
    (canonical_equal_of_embedding _ _ (RationalArithmetic.guard_congr (product_cell _ _ _ _ _ hi hj)
      (RationalFiniteSum.sum_well_formed _ _ _))
      (RationalArithmetic.guard_congr (multiplication_matrix_entry F' R' m' i j hi hj)
        (RationalPolynomialGaussianEmbedding.horner_canonical _ _ _)) g)
    (at_cell _ _ _ _ _ a hi hj)

theorem remainder_guard (p F G X m a b v j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (f : Γ ⊢[PRAAx] rows p F m)
    (h : Γ ⊢[PRAAx] rows p (iterate F G m (clock p a b v j) j) m) :
    Γ ⊢[PRAAx] guard p (clearing p v m) X m (unit m) j := by
  let R := iterate F G m (clock p a b v j) j
  have e := scalar_read p F G X m a b v j hp hm len hf hx
  have rep := TerminalInverseColumn.represented F R m hm hf (shape _ _ _ _ _)
  exact transfer _ _ _ F R m (trans e (symm rep))
    (TerminalLocalStandard.matrix p F R m hp hm hf (shape _ _ _ _ _) f h)

#print axioms remainder_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
