import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableValue

/-! Remove the initial zeros of a translated coefficient sum. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_sum (F G : PTm 2) (i M x y : PTm n)
    (zeroes : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      inst2 F (var 0) (Syn.shift x) ≐ qzero))
    (shifted : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 F (Syn.shift i + var 0) (Syn.shift x) ≐ inst2 G (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum F (i+M) x ≐ sum G M y := by
  ipra_induct_upto M using [subst_sum]
  · ipra_rw [add_zero] using [subst_sum]
    refine Prf.eqTrans ?_ ((GaussianRationalFiniteSum.sum_zero F x).eqTrans
      (GaussianRationalFiniteSum.sum_zero G y).eqSymm)
    refine sum_without_zero_tail F _ _ _ (zero_le _) ?_
    unfold zeroTail
    ipra_enter [hj,_lo] using [subst_qzero]
    exact zeroes.allOpen.wk.wk.impE hj
  · ipra_step [ih,hj] using [subst_sum]
    ipra_rw [add_succ] using [subst_sum]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (shifted.allOpen.wk.wk.impE hj)).eqTrans
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)

#print axioms offset_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
