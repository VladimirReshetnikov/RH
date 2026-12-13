import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableSupport

/-! Factor a column by shifting the right coefficient to its unpadded index. -/

set_option autoImplicit false
set_option maxHeartbeats 2290000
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

theorem scaled_cell (w b N P Q d k i j : PTm n) (hi : Γ ⊢[PRAAx] le i d)
    (hc : Γ ⊢[PRAAx] splits w b N P Q d k i j) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) (i+j)
      (pairT i (convolutionData w b N P Q d k)) ≐
      inst2 (multiplyBody terms) j (pairT
        (inst2 terms i (pairT (point w b N) (pairT P d))) (pairT (point w b N) (pairT Q k))) :=
  (shifted_cell _ _ _ _ _ _ _ _ _ hi).eqTrans ((distribute_weight _ _ _ _ _ hc).eqTrans
    ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (term_at _ _ _ _ _ _) (term_at _ _ _ _ _ _))).eqSymm)

theorem convolution_column (w b N P Q d k i : PTm n) (hi : Γ ⊢[PRAAx] le i d)
    (hc : Γ ⊢[PRAAx] compatible w b N P Q d k i) :
    Γ ⊢[PRAAx] column convolutionGrid i (succ (d+k)) (convolutionData w b N P Q d k) ≐
      qmul (inst2 terms i (pairT (point w b N) (pairT P d))) (value w b N Q k) := by
  refine Prf.eqTrans ?_ (sum_multiply terms _ (succ k) (pairT (point w b N) (pairT Q k)))
  refine Prf.eqTrans ?_ (offset_sum (columnBody convolutionGrid) _ i (succ k)
    (pairT i (convolutionData w b N P Q d k)) _ ?_ ?_)
  · refine sum_without_zero_tail _ _ _ _ (by ipra_le sl hi) ?_
    unfold zeroTail
    ipra_enter [_ha,h] using [subst_pairT,subst_convolutionData,subst_qzero]
    rw [← GaussianRationalFubini.column_body_at]
    exact high_cell _ _ _ _ _ _ _ _ _ h
  · ipra_enter [he] using [subst_pairT,subst_convolutionData,subst_qzero]
    rw [← GaussianRationalFubini.column_body_at]
    exact low_cell _ _ _ _ _ _ _ _ _ he
  · ipra_enter [hj] with [hi] using [subst_pairT,subst_convolutionData,subst_point,subst_inst2]
    rw [← GaussianRationalFubini.column_body_at]
    exact scaled_cell _ _ _ _ _ _ _ _ _ hi (hc.allOpen.wk.impE hj)

#print axioms scaled_cell
#print axioms convolution_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
