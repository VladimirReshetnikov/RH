import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotObservation

/-! Recover the full bounded list of digit tests by only observing
the orbit of the unit vector. The same integral matrix C is used at each time. -/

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
open TerminalLatticeChart (firstIntegral subst_cost)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def probes (p C X m : PTm n) :=
  let v := loss p C m
  Fm.all (lt (var 0) (succ (succ (Syn.shift m * Syn.shift v))) ⟶
    firstIntegral (Syn.shift p) (sample (Syn.shift C) (Syn.shift X) (Syn.shift m) (var 0)) (Syn.shift m))

theorem from_probes (p F G X C m a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (f : Γ ⊢[PRAAx] rows p F m)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hc : Γ ⊢[PRAAx] integralMatrix p C m)
    (h : Γ ⊢[PRAAx] probes p C X m) :
    Γ ⊢[PRAAx] digits p F G m a b (loss p C m) := by
  refine .andI f ?_
  ipra_enter [hi] with [hp,hm,len,hf,hx,hn,hc] using [Fermat.subst_prime,subst_length,
    subst_rowShape,subst_generated,subst_nonzero,subst_cost,subst_integralMatrix,
    subst_rows,subst_iterate,subst_clock,subst_loss]
  have t := h.allOpen
  simp only [Syn.shift,subst_loss] at t
  exact observe _ _ _ _ _ _ _ _ _ hp hm len hf hx hn hc (t.wk.impE hi)

#print axioms from_probes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
