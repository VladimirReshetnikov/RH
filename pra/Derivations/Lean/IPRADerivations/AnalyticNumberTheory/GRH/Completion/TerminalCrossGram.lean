import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossEntries

/-! A fixed rational polynomial matrix for all observations of the
paired completion. Evaluation commutes exactly with the crossed Gram
construction, even if the query is only an approximate root. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianScalarDeterminant (evaluatedTable evaluated_lookup)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable table_cell)
open TerminalCrossPolynomial (dot evaluation value)
open TerminalCrossStack (stack adjoint at_stack at_adjoint subst_stack subst_adjoint)
open TerminalRowMinorGram (crossGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalPolynomialMatrix (body)

def gram (P Q d h k : PTm n) :=
  RationalPolynomialMatrix.cross P Q d h k k

ipra_subst gram [RationalPolynomialMatrix.subst_cross]

theorem lookup (P Q d h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (gram P Q d h k) i j ≐ dot P Q d i j h :=
  RationalPolynomialMatrix.cross_lookup _ _ _ _ _ _ _ _ hi hj

theorem at_dot (P Q d h k i j z : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (dot P Q d i j h) (d+d) z ≐
      scalarDot (adjoint P d h k z) (stack false Q d h k z) h i j := by
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj] using [subst_stack,subst_adjoint]
  exact .andI (at_adjoint _ _ _ _ _ _ _ hi ht) (at_stack false _ _ _ _ _ _ _ ht hj)

theorem entry (P Q d h k i j z : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (gram P Q d h k) k (d+d)) k z) i j ≐
      cell (crossGram (one : PTm 2) (stack true P d h k z) (stack false Q d h k z) (one*h) k zero) i j := by
  have x := at_dot P Q d h k i j z hi hj
  refine (evaluated_lookup _ _ _ _ _ hi hj).eqTrans
    ((evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans ?_)
  refine (TerminalCrossPolynomial.congr (d := d+d) (z := z) (lookup P Q d h k i j hi hj)).eqTrans ?_
  exact x.eqTrans ((scalar_dot_congr (.eqRefl _) (.eqRefl _) (one_mul h).eqSymm (.eqRefl _)
    (.eqRefl _)).eqTrans (rectangular_product_lookup _ _ _ _ _ _ hi hj).eqSymm)

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGram
