import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding

/-! Decode a table of signed pairs as a rectangular matrix of rational integers.
Its Gaussian embedding reads the same signed values on the real axis. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalIntegralBlocks (integerRect)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalSupMetric (subst_denominatorOf)
open SourceCoefficientReductionSignedScalar (code_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (z : PTm n) := integerCode (⟨fstT z, sndT z⟩ : ZT n)
def signedBody : PTm 3 := signed (cell (var 2) (var 0) (var 1))
def literal (Z b N : PTm n) := table signedBody b N Z

ipra_subst signed [subst_integerCode,ZT.subst]
ipra_subst literal [subst_table]

theorem literal_cell (Z b k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (literal Z b k) i j ≐ signed (cell Z i j) := by
  simpa only [literal,signedBody,subst_signed,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup signedBody b k Z i j hi hj

theorem literal_integer (Z b k : PTm n) : Γ ⊢[PRAAx] integerRect (literal Z b k) b k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_literal,subst_cell,subst_denominatorOf]
  exact (congrSucc (congrSnd (literal_cell _ _ _ _ _ hi hj))).eqTrans (code_denominator _)

theorem literal_at (Z b N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matrix (literal Z b N) b N) i j ≐ embed (signed (cell Z i j)) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr (literal_cell _ _ _ _ _ hi hj))

#print axioms literal_cell
#print axioms literal_integer
#print axioms literal_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
