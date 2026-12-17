import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedTable

/-! # Gaussian matrices of signed integers

Decoding signed pairs directly in the Gaussian scalar domain gives the
same entries as first decoding a rational matrix and then embedding it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCoefficientCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalReferenceGram (literal literal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Interpret the two fields as the positive and negative parts of an integer. -/
def integerScalar (z : PTm n) : PTm n :=
  embed (integerCode (⟨fstT z, sndT z⟩ : ZT n))

ipra_subst integerScalar [subst_embed,subst_integerCode,ZT.subst,subst_fstT,subst_sndT]

private def integerBody : PTm 3 := integerScalar (cell (var 2) (var 0) (var 1))

/-- Embed a rectangular table of signed pairs into the actual Gaussian scalar domain. -/
def integerTable (Z R N : PTm n) : PTm n := table integerBody R N Z

ipra_subst integerTable [subst_table]

theorem integer_at (Z R N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable Z R N) i j ≐ integerScalar (cell Z i j) := by
  simpa only [integerTable,integerBody,subst_integerScalar,subst_cell,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup integerBody R N Z i j hi hj

theorem literal_table (Z b k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix (literal Z b k) b k) i j ≐ cell (integerTable Z b k) i j :=
  (literal_at Z b k i j hi hj).eqTrans (integer_at Z b k i j hi hj).eqSymm

#print axioms integer_at
#print axioms literal_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCoefficientCertificate

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar

open_ipra
open TerminalIntegralCoefficientCertificate (integerScalar)

variable {n : ℕ}

/-- The scalar read by the certificate from a cell is the scalar of its two parts. -/
theorem integer_scalar_eq (z : PTm n) : integerScalar z = signed (fstT z) (sndT z) := rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
