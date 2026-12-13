import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! Ascending coefficients of the Gaussian product, including degrees
outside its horizon. Both factor readers pad by zero, so the sum has
exactly the splits i + (l − i) of the requested degree l. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalDegreeConvolution (degreeConvolution product_exponent_at_degree)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside data subst_data
    getP getQ getN getM getE)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalFiniteSum (sum subst_sum)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral prefix_integral_at)
open SourceCoefficientReductionIntegerReading
  (integral subst_integral integral_zero integral_mul integral_congr)
open RetainedGaussianZeroTail (sum_without_zero_tail zeroTail)
open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedConvolutionTerm (A B d e l i : PTm n) :=
  qmul (exponentCoefficient A d i) (exponentCoefficient B e (monus l i))
ipra_subst paddedConvolutionTerm

def paddedConvolutionBody : PTm 2 :=
  paddedConvolutionTerm (getP (var 1)) (getQ (var 1)) (getN (var 1))
    (getM (var 1)) (getE (var 1)) (var 0)

theorem padded_convolution_body_at (A B d e l i : PTm n) :
    Γ ⊢[PRAAx] inst2 paddedConvolutionBody i (data A B d e l) ≐ paddedConvolutionTerm A B d e l i := by
  ipra_eval [paddedConvolutionBody,subst_paddedConvolutionTerm,data,getP,getQ,getN,getM,getE]

private theorem common_prefix (A B d e l m : PTm n)
    (hm : Γ ⊢[PRAAx] le m d) (hl : Γ ⊢[PRAAx] le m l) :
    Γ ⊢[PRAAx] sum degreeBody (succ m) (data A B d e l) ≐
      sum paddedConvolutionBody (succ m) (data A B d e l) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [hi] with [hm,hl] using [subst_data]
  have h := Order.le_of_lt_succ hi
  refine (degree_body_at _ _ _ _ _ _).eqTrans ((term_inside _ _ _ _ _ _ (le_trans h hl)).eqTrans ?_)
  exact (qmul_congr (exponent_inside _ _ _ (le_trans h hm)).eqSymm (.eqRefl _)).eqTrans
    (padded_convolution_body_at _ _ _ _ _ _).eqSymm

private theorem left_zero (A B d e l i : PTm n) (hi : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] inst2 paddedConvolutionBody i (data A B d e l) ≐ qzero :=
  (padded_convolution_body_at _ _ _ _ _ _).eqTrans
    ((qmul_congr (exponent_outside _ _ _ hi) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem degree_to_padded (A B d e l : PTm n) :
    Γ ⊢[PRAAx] degreeConvolution A B d e l ≐
      sum paddedConvolutionBody (succ l) (data A B d e l) := by
  ipra_cases (lt_or_le l d) as [lt,ge]
  · refine Prf.eqTrans ?_ (common_prefix A B d e l l (le_of_lt lt) (le_refl _))
    refine sum_without_zero_tail degreeBody _ _ _ (le_trans lt (le_succ_self _)) ?_
    unfold zeroTail
    ipra_enter [_hi,h] using [subst_data]
    exact (degree_body_at _ _ _ _ _ _).eqTrans (term_after _ _ _ _ _ _ h)
  · refine (common_prefix A B d e l d (le_refl _) ge).eqTrans (Prf.eqSymm ?_)
    refine sum_without_zero_tail _ _ _ _ (by ipra_le sl ge) ?_
    unfold zeroTail
    ipra_enter [_hi,h] using [subst_data]
    exact left_zero _ _ _ _ _ _ h

private theorem outside_split (A B d e l i : PTm n)
    (outside : Γ ⊢[PRAAx] lt (d+e) l) (hi : Γ ⊢[PRAAx] le i l) :
    Γ ⊢[PRAAx] inst2 paddedConvolutionBody i (data A B d e l) ≐ qzero := by
  ipra_cases (lt_or_le d i) as [large,small] with [outside,hi]
  · exact left_zero _ _ _ _ _ _ large
  · have h : le i d :: Γ ⊢[PRAAx] lt e (monus l i) := by
      ipra_le sl outside + sl small with - natEq (eq_add_of_le hi)
    exact (padded_convolution_body_at _ _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (exponent_outside _ _ _ h)).eqTrans (qmul_zero_right _))

theorem product_padded_convolution (A B d e l : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (product A B d e) (d+e) l ≐
      sum paddedConvolutionBody (succ l) (data A B d e l) := by
  ipra_cases (lt_or_le (d+e) l) as [outside,inside]
  · refine (exponent_outside _ _ _ outside).eqTrans (Prf.eqSymm ?_)
    refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_zero paddedConvolutionBody (data A B d e l))
    refine sum_without_zero_tail _ _ _ _ (zero_le _) ?_
    unfold zeroTail
    ipra_enter [hi,_lower] with [outside] using [subst_data]
    exact outside_split _ _ _ _ _ _ outside (Order.le_of_lt_succ hi)
  · exact (product_exponent_at_degree _ _ _ _ _ inside).eqTrans (degree_to_padded _ _ _ _ _)

#print axioms padded_convolution_body_at
#print axioms degree_to_padded
#print axioms product_padded_convolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
