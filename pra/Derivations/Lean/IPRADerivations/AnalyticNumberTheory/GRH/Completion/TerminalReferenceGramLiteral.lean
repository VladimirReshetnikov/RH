import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramTransfer

/-! Read a rational filling matrix from signed integer witness
cells. The same decoded entries determine a valid filling bound. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open TerminalGeneratorFilling (filling line)
open TerminalIntegralCoefficientCertificate (integerScalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (z : PTm n) := integerCode (⟨fstT z, sndT z⟩ : ZT n)
def signedBody : PTm 3 := signed (cell (var 2) (var 0) (var 1))
def literal (Z b N : PTm n) := table signedBody b N Z
def budget (F b N : PTm n) := cap (matrix F b N) b N

ipra_subst signed [subst_integerCode,ZT.subst]
ipra_subst literal [subst_table]
ipra_subst budget [subst_cap,subst_matrix]

theorem literal_at (Z b N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matrix (literal Z b N) b N) i j ≐ integerScalar (cell Z i j) := by
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr ?_)
  change Γ ⊢[PRAAx] cell (literal Z b N) i j ≐ signed (cell Z i j)
  simpa only [literal,signedBody,subst_signed,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup signedBody b N Z i j hi hj

theorem filling_bound (F b N : PTm n) :
    Γ ⊢[PRAAx] filling F b N (budget F b N) := by
  unfold filling line
  ipra_enter [hi,hj] using [subst_budget,subst_cell]
  exact bound_congr (matrix_lookup _ _ _ _ _ hi hj) (.eqRefl _) (.eqRefl _)
    (cap_at _ _ _ _ _ hi hj)

#print axioms literal_at
#print axioms filling_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
