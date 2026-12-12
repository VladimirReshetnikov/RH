import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotDual

/-! The observable is one column of C X^j. A fixed integral
multiple of the left inverse recovers the cleared remainder. -/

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
open TerminalLatticeChart (cost left divide covered cancel integral_left left_eq divide_integral)
open TerminalIndexSplit (dilate dilate_lift integral_dilate)
open TerminalIndexedMatrix (assoc)
open TerminalIndexedColumn (first restrict join)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPrimeValuation (value_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem recover (A C D W V m : PTm n)
    (q : Γ ⊢[PRAAx] same (mul (lift A m) (lift C m) m) (lift D m) m)
    (h : Γ ⊢[PRAAx] first (mul (lift C m) (lift W m) m) (lift V m) m) :
    Γ ⊢[PRAAx] first (lift (product D W m) m) (lift (product A V m) m) m := by
  have a := trans (lift_product D W m) (compose (symm q) (refl (lift W m) m))
  have b := trans a (assoc (lift A m) (lift C m) (lift W m) m)
  exact join (restrict b) (join (TerminalIndexedColumn.compose (lift A m) h)
    (restrict (symm (lift_product A V m))))

theorem readback (p F G X C m a b V j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hc : Γ ⊢[PRAAx] integralMatrix p C m)
    (hv : Γ ⊢[PRAAx] integralMatrix p V m)
    (h : Γ ⊢[PRAAx] first (mul (lift C m) (lift (walk X (unit m) m j) m) m) (lift V m) m) :
    Γ ⊢[PRAAx] rows p (iterate F G m (clock p a b (loss p C m) j) j) m := by
  have d := dual p C m hp hn hc
  have e := scalar_read p F G X m a b (loss p C m) j hp hm len hf hx
  have t := recover _ _ _ _ _ _ d.andE₂ h
  have u := TerminalIndexedLattice.compose _ _ _ _ hp d.andE₁ hv
  exact TerminalIndexedReadback.rows p F G m (clock p a b (loss p C m) j) j (back p C m) V
    (normalize_well_formed _ _ (pw_one_le (le_trans (le_succ_self one) hp.andE₁) _))
    (join (restrict (symm e)) t) u

#print axioms readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
