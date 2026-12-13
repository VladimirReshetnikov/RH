import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableCells

/-! Only pairs of nonzero coefficients require a proof that the encoded exponents add without a carry. -/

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

def splits (w b N P Q d k i j : PTm n) :=
  neg (exponentCoefficient P d i ≐ qzero) ⟶ neg (exponentCoefficient Q k j ≐ qzero) ⟶
    monomial w b N (i+j) ≐ qmul (monomial w b N i) (monomial w b N j)
ipra_subst splits

def compatible (w b N P Q d k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶
    splits (Syn.shift w) (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q)
      (Syn.shift d) (Syn.shift k) (Syn.shift i) (var 0))
ipra_subst compatible [Syn.subst_shift,Syn.shift_subst]

theorem distribute_weight (x y z a c : PTm n)
    (h : Γ ⊢[PRAAx] neg (a ≐ qzero) ⟶ neg (c ≐ qzero) ⟶ x ≐ qmul y z) :
    Γ ⊢[PRAAx] qmul x (qmul a c) ≐ qmul (qmul y a) (qmul z c) := by
  ipra_cases (eq_or_ne a qzero) as [ha,ha] with [h]
  · exact (qmul_congr (.eqRefl _) ((qmul_congr ha (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
      ((qmul_zero_right _).eqTrans ((qmul_congr ((qmul_congr (.eqRefl _) ha).eqTrans
        (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)
  ipra_cases (eq_or_ne c qzero) as [hc,hc] with [h,ha]
  · exact (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) hc).eqTrans (qmul_zero_right _))).eqTrans
      ((qmul_zero_right _).eqTrans ((qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) hc).eqTrans
        (qmul_zero_right _))).eqTrans (qmul_zero_right _)).eqSymm)
  exact (qmul_congr ((h.impE ha).impE hc) (.eqRefl _)).eqTrans (qmul_shuffle _ _ _ _)

#print axioms distribute_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
