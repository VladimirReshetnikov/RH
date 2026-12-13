import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableOffset

/-! Encode the ascending convolution of two polynomial buffers as a weighted grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

def convolutionData (w b N P Q d k : PTm n) :=
  pairT (point w b N) (pairT (pairT P d) (pairT Q k))
ipra_subst convolutionData

def convolutionGrid : PTm 3 :=
  let x := fstT (var 2)
  let p := fstT (sndT (var 2))
  let q := sndT (sndT (var 2))
  qmul (inst2 weight (var 0) x)
    (degreeTerm (fstT p) (fstT q) (sndT p) (sndT q) (var 0) (var 1))

theorem convolution_at (w b N P Q d k e i : PTm n) :
    Γ ⊢[PRAAx] inst3 convolutionGrid e i (convolutionData w b N P Q d k) ≐
      qmul (monomial w b N e) (degreeTerm P Q d k e i) := by
  ipra_eval [convolutionGrid,convolutionData,point,weight,subst_monomial,subst_inst2,subst_qmul,
    subst_degreeTerm]

theorem convolution_row (w b N P Q d k e : PTm n) (he : Γ ⊢[PRAAx] le e (d+k)) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row convolutionGrid e (succ d)
      (convolutionData w b N P Q d k) ≐
      qmul (monomial w b N e) (exponentCoefficient (product P Q d k) (d+k) e) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (product_exponent_at_degree _ _ _ _ _ he).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply degreeBody _ _ (data P Q d k e))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_convolutionData,subst_monomial,subst_pairT,subst_data]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (degree_body_at _ _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem convolution_rows (w b N P Q d k : PTm n) :
    Γ ⊢[PRAAx] value w b N (product P Q d k) (d+k) ≐
      rowFirst convolutionGrid (succ (d+k)) (succ d) (convolutionData w b N P Q d k) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] using [subst_pairT,subst_convolutionData,subst_point,subst_product]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (term_at _ _ _ _ _ _).eqTrans ((convolution_row _ _ _ _ _ _ _ _
    (Common.le_of_lt_succ he)).eqSymm.eqTrans (row_sum_at _ _ _ _).eqSymm)

#print axioms convolution_at
#print axioms convolution_row
#print axioms convolution_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
