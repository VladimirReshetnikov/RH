import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableConvolution

/-! In each column only the translated support of the second polynomial can contribute. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent totalDegree
  digit_of_exponent_sum labelRange subst_labelRange labelPowerSum subst_labelPowerSum)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero canonical)
open GaussianRationalReciprocal (power subst_power power_zero power_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right qone_canonical)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_multiply)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (row column rowBody columnBody row_entry column_entry
  rowSumBody columnSumBody row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open RetainedGaussianZeroTail (sum_without_zero_tail zeroTail)
open GaussianRationalDegreeConvolution (degreeConvolution degreeTerm subst_degreeTerm product_exponent_at_degree)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside exponent_outside data subst_data)
open GaussianRationalPolynomialProduct (product subst_product)
open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalFiniteSum (multiplyBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem low_cell (w b N P Q d k i e : PTm n) (he : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) e
      (pairT i (convolutionData w b N P Q d k)) ≐ qzero :=
  (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (term_after _ _ _ _ _ _ he)).eqTrans (qmul_zero_right _)))

theorem high_cell (w b N P Q d k i e : PTm n) (he : Γ ⊢[PRAAx] le (i + succ k) e) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) e
      (pairT i (convolutionData w b N P Q d k)) ≐ qzero := by
  have h := le_trans (le_add_right _ _) he
  have hk : Γ ⊢[PRAAx] lt k (monus e i) := by ipra_le sl he with - natEq (eq_add_of_le h)
  refine (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_congr (.eqRefl _) ((term_inside _ _ _ _ _ _ h).eqTrans ?_)).eqTrans (qmul_zero_right _)
  exact (qmul_congr (.eqRefl _) (exponent_outside _ _ _ hk)).eqTrans (qmul_zero_right _)

theorem shifted_cell (w b N P Q d k i j : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) (i+j)
      (pairT i (convolutionData w b N P Q d k)) ≐
      qmul (monomial w b N (i+j)) (qmul (exponentCoefficient P d i) (exponentCoefficient Q k j)) := by
  refine (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine qmul_congr (.eqRefl _) ((term_inside _ _ _ _ _ _ (le_add_right _ _)).eqTrans ?_)
  refine qmul_congr (exponent_inside _ _ _ hi).eqSymm ?_
  ipra_rw [add_monus'] using [subst_exponentCoefficient]

#print axioms low_cell
#print axioms high_cell
#print axioms shifted_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
