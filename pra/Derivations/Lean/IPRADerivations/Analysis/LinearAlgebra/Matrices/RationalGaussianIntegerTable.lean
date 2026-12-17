import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerReading
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! Read a rectangular Gaussian table as rational integers. On integral
entries its embedding gives the canonical Gaussian value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegerTable

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar (code_denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianTranslatedNonconstant (recode)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalSupMetric (subst_denominatorOf)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z b k i j ℓ : PTm n}

def read (z : PTm n) := integerCode (⟨integerPos z, integerNeg z⟩ : ZT n)
private def body : PTm 3 := read (cell (var 2) (var 0) (var 1))
def lift (Z b k : PTm n) := table body b k Z
def row (Z i k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ integral (cell (Syn.shift Z) (Syn.shift i) (var 0)))
def integralCells (Z b k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶ row (Syn.shift Z) (var 0) (Syn.shift k))

ipra_subst read [subst_integerCode,ZT.subst]
ipra_subst lift [subst_table]
ipra_subst row [Syn.shift_subst,Syn.subst_shift]
ipra_subst integralCells [Syn.shift_subst,Syn.subst_shift]

theorem at_cell (h : Γ ⊢[PRAAx] integralCells Z b k)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] integral (cell Z i j) := by
  have r : Γ ⊢[PRAAx] row Z i k := by
    ipra_elim h at i with [hi] using [integralCells,subst_row]
  ipra_elim r at j with [hj] using [row,subst_integral,subst_cell]

theorem lookup (Z : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (lift Z b k) i j ≐ read (cell Z i j) := by
  simpa only [lift,body,subst_read,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup body b k Z i j hi hj

theorem embedded (h : Γ ⊢[PRAAx] integralCells Z b k)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix (lift Z b k) b k) i j ≐ recode (cell Z i j) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (lookup Z hi hj)).eqTrans (at_cell h hi hj).eqSymm)

theorem integer (Z b k : PTm n) : Γ ⊢[PRAAx] integerRect (lift Z b k) b k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_denominatorOf,subst_lift]
  ipra_rw [lookup _ hi hj] using [subst_denominatorOf]
  exact code_denominator _

theorem local_integral (Z b k : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    Γ ⊢[PRAAx] integralRect ℓ (lift Z b k) b k :=
  integral_of_integer hp (integer Z b k)

#print axioms embedded
#print axioms local_integral

end LeanProofs.IPRA.Analysis.RationalIntegerTable
