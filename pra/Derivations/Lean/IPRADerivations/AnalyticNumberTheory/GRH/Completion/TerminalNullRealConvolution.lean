import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealBuffer

/-! Every term of the Cauchy product with a filling minor is a real
integer, including splits beyond either polynomial's support. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical subst_sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalDegreeConvolution (degreeTerm degreeConvolution)
open GaussianRationalLowCoefficientConvolution (data subst_data)
open TerminalFillingPolynomialMinor (polynomialMinor horizon subst_polynomialMinor subst_horizon)
open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realInteger_degree_term (P N E b m e i : PTm n)
    (h : Γ ⊢[PRAAx] realBuffer P N) :
    Γ ⊢[PRAAx] realInteger (degreeTerm P (polynomialMinor E b m (horizon E b m))
      N (m*horizon E b m) e i) := by
  ipra_cases (lt_or_le e i) as [after,inside] with [h]
  · exact realInteger_congr (term_after _ _ _ _ _ _ after) realInteger_zero
  exact realInteger_congr (term_inside _ _ _ _ _ _ inside) (realInteger_mul
    (realBuffer_at P N _ h (Common.monus_le_self _ _)) (realInteger_minor _ _ _ _))

theorem realInteger_convolution (P N E b m e : PTm n)
    (h : Γ ⊢[PRAAx] realBuffer P N) :
    Γ ⊢[PRAAx] realInteger (degreeConvolution P (polynomialMinor E b m (horizon E b m))
      N (m*horizon E b m) e) := by
  unfold degreeConvolution
  apply realInteger_sum
  ipra_enter [hi] with [h] using [subst_realBuffer,subst_data,subst_polynomialMinor,subst_horizon]
  exact realInteger_congr (degree_body_at _ _ _ _ _ (var 0)) (realInteger_degree_term _ _ _ _ _ _ _ h)

#print axioms realInteger_degree_term
#print axioms realInteger_convolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
