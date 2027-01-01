import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct
import IPRADerivations.Analysis.Polynomials.Determinants.ColumnLabelBounds
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Kronecker powers on a filling

Setting variable j to z^(b^j) specializes every labelled minor to
the corresponding univariate minor. The same assignment evaluates
their product, including any repetitions of the variables. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarDeterminant (scalar_det_congr scalarCellsEqual scalarRowEqual)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange columns_label_range_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at)
open TerminalFillingPolynomialProduct (fillingPolynomial filling_polynomial_value scalar_column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powersBody : PTm 2 :=
  GaussianRationalReciprocal.power (sndT (var 1)) (pw (fstT (var 1)) (var 0))

def powerVector (b z U : PTm n) :=
  sequence powersBody U (pairT b z)
ipra_subst powerVector

theorem power_vector_at (b z U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (powerVector b z U) i ≐ GaussianRationalReciprocal.power z (pw b i) := by
  ipra_seq hi [powersBody,GaussianRationalReciprocal.subst_power,pw,subst_ap2]

theorem power_cell (E b h z U i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) (range : Γ ⊢[PRAAx] lt (cell E i j) U) :
    Γ ⊢[PRAAx] cell (evaluation (powerVector b z U) E h) i j ≐ cell (scalarTable E b h z) i j :=
  (evaluation_at _ _ _ _ _ hi hj).eqTrans
    ((power_vector_at _ _ _ _ range).eqTrans (scalar_at E b h z i j hi hj).eqSymm)

theorem power_column (F b r z U j : PTm n)
    (bounds : Γ ⊢[PRAAx] columnsLabelRange F r U) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] columnValue (powerVector b z U) (entry F j) ≐
      inst2 TerminalFillingPolynomialProduct.scalarBody j (pairT F (pairT b z)) := by
  refine Prf.eqTrans ?_ (scalar_column_at F b j z).eqSymm
  unfold columnValue
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [bounds,hj] using [subst_columnsLabelRange,subst_entry,
    subst_evaluation,subst_powerVector,subst_scalarTable]
  exact value_equal_of_code (power_cell _ _ _ _ _ _ _ ha hk
    (columns_label_range_at _ _ _ _ _ _ bounds hj ha hk))

theorem power_specialization (F b r z U : PTm n)
    (bounds : Γ ⊢[PRAAx] columnsLabelRange F r U) :
    Γ ⊢[PRAAx] fillingValue (powerVector b z U) F r ≐
      GaussianRationalHorner.evaluate (fillingPolynomial F b r) z := by
  refine Prf.eqTrans ?_ (filling_polynomial_value F b r z).eqSymm
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [bounds] using [subst_columnsLabelRange,subst_powerVector,subst_pairT]
  exact (evaluate_at _ _ _).eqTrans (power_column _ _ _ _ _ _ bounds hj)

#print axioms subst_powerVector
#print axioms power_vector_at
#print axioms power_cell
#print axioms power_column
#print axioms power_specialization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
