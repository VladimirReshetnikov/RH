import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableColumn

/-! Read the convolution in the other direction and factor the value. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem product_value (w b N P Q d k : PTm n)
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      compatible (Syn.shift w) (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q)
        (Syn.shift d) (Syn.shift k) (var 0))) :
    Γ ⊢[PRAAx] value w b N (product P Q d k) (d+k) ≐
      qmul (value w b N P d) (value w b N Q k) := by
  refine (convolution_rows _ _ _ _ _ _ _).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((sum_multiply terms (value w b N Q k) (succ d)
    (pairT (point w b N) (pairT P d))).eqTrans (qmul_commutative _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_convolutionData,subst_point,subst_value]
  rw [← GaussianRationalFubini.column_sum_body_at]
  refine (column_sum_at _ _ _ _).eqTrans ((convolution_column _ _ _ _ _ _ _ _
    (Common.le_of_lt_succ hi) (hc.allOpen.wk.impE hi)).eqTrans ?_)
  exact (qmul_commutative _ _).eqTrans (multiply_body_at _ _ _ _).eqSymm

#print axioms product_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
