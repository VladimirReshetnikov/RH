import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotLength
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotRemainder

/-! Prove the required moment bounds with scalar quotient remainders
through m·v+1. There is no splitting hypothesis on the monic polynomial. -/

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

def digits (p F G m a b v : PTm n) :=
  rows p F m ⋏ Fm.all (lt (var 0) (succ (succ (Syn.shift m * Syn.shift v))) ⟶
    rows (Syn.shift p) (iterate (Syn.shift F) (Syn.shift G) (Syn.shift m)
      (clock (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift v) (var 0)) (var 0)) (Syn.shift m))

theorem by_digits (p F G X m a b v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (h : Γ ⊢[PRAAx] digits p F G m a b v) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (clearing p v m) X m := by
  refine .andI (TerminalLocalDiagonal.valuation _ _ _ _ hp).andE₁ ?_
  ipra_rw [length_eq p v m hp] using [subst_horizon]
  unfold horizon
  have f := h.andE₁
  ipra_enter [hi,_fits] with [hp,hm,len,hf,hx,f] using [subst_run,subst_guard,
    Fermat.subst_prime,subst_length,subst_rowShape,subst_generated,subst_rows,subst_clearing]
  ipra_rw [start] using [subst_guard]
  have z := h.andE₂.allOpen.wk.wk.impE hi
  exact remainder_guard _ _ _ _ _ _ _ _ _ hp hm len hf hx f z

#print axioms by_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
