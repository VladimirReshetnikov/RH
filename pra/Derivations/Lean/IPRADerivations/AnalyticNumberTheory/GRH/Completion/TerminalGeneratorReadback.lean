import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorResidual
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerLipschitz

/-! Evaluate the recovered polynomial in its actual descending order.
A later root query may differ from the generator sample. Both the
evaluation error and the permitted displacement are measured using
bounds independent of the sampled denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_pred slot_range)
open GaussianRationalDistanceOrder
  (distance_triangle_same distance_congr distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalHornerLipschitz (constant evaluation_bound)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalIntegerNormalization (positive_form)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open TerminalGeneratorCoefficients (column coefficient_at small fits cap descending)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorRank (denominator)
open TerminalGeneratorResidual (prediction at_image loss)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (P m z : PTm n) := RationalConstantEvaluation.value P m z
def charge (m H Q B : PTm n) := constant (pred m) (one+H) (cap m H Q B) + loss m H Q B

ipra_subst value [RationalConstantEvaluation.subst_value]
ipra_subst charge

theorem readback (A P m i : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (prediction A P m) i zero ≐ value P m (entry A i) := by
  have hm := le_trans (Common.one_le_succ _) hi
  have len := (coefficients_length (Γ := Γ) P m).eqTrans (positive_form hm)
  refine (right_map_cell (W A m) (column P m) m m m i zero hi hm).eqTrans ?_
  refine Prf.eqTrans ?_ (evaluate_power_sum _ _ _ len).eqSymm
  unfold powerSum
  refine Prf.eqTrans ?_ (sum_index_congr termBody (positive_form hm) (.eqRefl _))
  unfold scalarDot
  ipra_qsum_congr [hj] with [ha,hi,hm]
  ipra_scope j sh Δ shifting [A,P,m,i]
  have g := (W_lookup A' m' i' j hi hj).eqTrans (weight_upper _ _ _ (lt_congr (.eqRefl _) ha.eqSymm hi))
  have c := (coefficient_at P' m' j hj).eqTrans
    ((coefficient_lookup P' m' (slot m' j) (slot_range m' j hj)).eqSymm.eqTrans
      (entry_congr (.eqRefl _) (slot_pred m' j hm)))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr g c).eqTrans
    ((qmul_commutative _ _).eqTrans
      (term_body_at (coefficients P' m') (pred m') (entry A' i') j).eqSymm))

theorem all_coefficients (P m C : PTm n) (h : Γ ⊢[PRAAx] small P m C) :
    Γ ⊢[PRAAx] coefficientBounds (coefficients P m) C := by
  unfold coefficientBounds GaussianMonicResidualRadius.euclideanCoefficientBounds
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [P,m]
  have b := lt_congr (.eqRefl _) (coefficients_length P' m') hi
  exact bound_congr (coefficient_lookup _ _ _ b).eqSymm (.eqRefl _) (.eqRefl _) (descending _ _ _ _ h b)

theorem nearby (A P V m H Q B D i z R : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D) (ok : Γ ⊢[PRAAx] close A m D)
    (hv : Γ ⊢[PRAAx] images V m B) (f : Γ ⊢[PRAAx] fits A P V m D)
    (hi : Γ ⊢[PRAAx] lt i m) (hR : Γ ⊢[PRAAx] le one R) (hr : Γ ⊢[PRAAx] le R D)
    (near : Γ ⊢[PRAAx] distanceBounded z (entry A i) one R) :
    Γ ⊢[PRAAx] distanceBounded (value P m z) (entry V i) (charge m H Q B) R := by
  have hm := le_trans (Common.one_le_succ _) hi
  have len := (coefficients_length (Γ := Γ) P m).eqTrans (positive_form hm)
  have b := TerminalGeneratorCoefficients.coefficients _ _ _ _ _ _ _ _ ha hH hQ h sep pay ok hv f
  have e := at_image A P V m H Q B D i ha hH hQ h sep pay ok hv f hi
  ipra_specialize h at i as w with [hi] using [images]
  have a := norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hR near) w
  have t := evaluation_bound _ _ _ _ _ _ _ _ len (all_coefficients _ _ _ b) a
    (bounded_radius_mono_one (le_add_left _ one) w) hR near
  exact distance_triangle_same _ _ _ _ _ _ hR
    (distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) t)
    (distance_radius_mono_den hR hr (distance_congr (readback _ _ _ _ ha hi) (.eqRefl _)
      (.eqRefl _) (.eqRefl _) e))

#print axioms readback
#print axioms all_coefficients
#print axioms nearby

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorReadback
