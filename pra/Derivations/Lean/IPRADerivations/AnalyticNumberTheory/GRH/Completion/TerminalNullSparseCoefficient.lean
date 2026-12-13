import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseCoefficientConvolution

/-! Read a product coefficient by its finite ascending convolution
modulo q. Only the source coefficients within the two declared
horizons must be integral. The output degree l is arbitrary. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftConvolutionData (q A B d e l : PTm n) := pairT q (data A B d e l)
ipra_subst liftConvolutionData

def liftConvolutionTerm (q A B d e l i : PTm n) :=
  integerLift q (exponentCoefficient A d i) * integerLift q (exponentCoefficient B e (monus l i))
ipra_subst liftConvolutionTerm

def liftConvolutionBody : PTm 2 :=
  let x := sndT (var 1)
  liftConvolutionTerm (fstT (var 1)) (getP x) (getQ x) (getN x) (getM x) (getE x) (var 0)

theorem lift_convolution_body_at (q A B d e l i : PTm n) :
    Γ ⊢[PRAAx] inst2 liftConvolutionBody i (liftConvolutionData q A B d e l) ≐
      integerLift q (exponentCoefficient A d i) * integerLift q (exponentCoefficient B e (monus l i)) := by
  change Γ ⊢[PRAAx] _ ≐ liftConvolutionTerm q A B d e l i
  ipra_eval [liftConvolutionBody,liftConvolutionData,subst_liftConvolutionTerm,data,getP,getQ,getN,getM,getE]

theorem prefix_integral_all (A d i : PTm n) (ha : Γ ⊢[PRAAx] prefixIntegral A d) :
    Γ ⊢[PRAAx] integral (exponentCoefficient A d i) := by
  ipra_cases (lt_or_le d i) as [outside,inside] with [ha]
  · exact integral_congr (exponent_outside _ _ _ outside).eqSymm integral_zero
  · exact prefix_integral_at _ _ _ ha (Order.lt_succ_of_le inside)

private theorem lift_product_pair (q A B d e l i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] integral (inst2 paddedConvolutionBody i (data A B d e l)) ⋏
      rem (integerLift q (inst2 paddedConvolutionBody i (data A B d e l))) q ≐
        rem (inst2 liftConvolutionBody i (liftConvolutionData q A B d e l)) q := by
  have a := prefix_integral_all _ _ i ha
  have b := prefix_integral_all _ _ (monus l i) hb
  ipra_rw [padded_convolution_body_at,lift_convolution_body_at] using [subst_integerLift,subst_integral]
  exact .andI (integral_mul _ _ a b) (lift_mul _ _ _ hq a b)

theorem lift_product_integral (q A B d e l : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] integral (exponentCoefficient (product A B d e) (d+e) l) ⋏
      rem (integerLift q (exponentCoefficient (product A B d e) (d+e) l)) q ≐
        rem (ap2 (sumF liftConvolutionBody) (succ l) (liftConvolutionData q A B d e l)) q := by
  ipra_rw [product_padded_convolution] using [subst_integerLift,subst_integral]
  refine lift_sum _ _ _ _ _ _ hq ?_
  unfold liftedTerms
  ipra_enter [_hi] with [hq,ha,hb] using [subst_prefixIntegral,subst_data,subst_liftConvolutionData]
  exact lift_product_pair _ _ _ _ _ _ _ hq ha hb

theorem lift_product_coefficient (q A B d e l : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] rem (integerLift q (exponentCoefficient (product A B d e) (d+e) l)) q ≐
      rem (ap2 (sumF liftConvolutionBody) (succ l) (liftConvolutionData q A B d e l)) q :=
  (lift_product_integral q A B d e l hq ha hb).andE₂

theorem product_prefix_integral (A B d e : PTm n)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] prefixIntegral (product A B d e) (d+e) := by
  unfold prefixIntegral
  ipra_enter [_hi] with [ha,hb] using [subst_prefixIntegral,subst_product]
  exact (lift_product_integral one _ _ _ _ _ (le_refl one) ha hb).andE₁

#print axioms lift_convolution_body_at
#print axioms prefix_integral_all
#print axioms lift_product_integral
#print axioms lift_product_coefficient
#print axioms product_prefix_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
