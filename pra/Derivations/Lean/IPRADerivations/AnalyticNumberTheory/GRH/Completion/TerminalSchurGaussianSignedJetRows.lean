import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMajorant
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedPaddedMajorant
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianRationalExponentialMagnitude

/-! Turn a local norm estimate against the original radial Gaussian into
a positive rational majorant at the chosen signed box observation. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayOrder (signedTime original_decay_nonnegative_representative)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameEquivalence (cross_diagonal_at cross_symm)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalAxisMajorant (dominates pad pad_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRealExponentialPositiveRepresentative (positiveF positiveData sample_nonnegative sample_canonical)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the specified observation clock use a positive representative
of the decay and pay three dyadic units of observation allowance. -/
def positiveSample (r A B : PTm n) := ap2 positiveF r (positiveData (signedTime A B))
def paddedSample (r A B : PTm n) := pad (positiveSample r A B) (succ two) (unit r)

ipra_subst positiveSample [signedTime]
ipra_subst paddedSample [two]

private theorem positive_bound (r A B : PTm n) :
    Γ ⊢[PRAAx] dominates (positiveSample r A B) (positiveSample r A B) := by
  let s := signedTime A B
  let q := positiveSample r A B
  have hp : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive q := sample_nonnegative s r
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q := sample_canonical s r
  exact .andI hp.andE₁ (.andI hp.andE₂ (GaussianRationalExponentialMagnitude.positive_self q hp hc))

private theorem positive_near (r A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 decayF r (decayData A B)) (positiveSample r A B) two (unit r) :=
  cross_diagonal_at r (cross_symm _ _ _ _ (original_decay_nonnegative_representative A B hB))

theorem padded_distance (r A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] distanceBounded (paddedSample r A B) (ap2 decayF r (decayData A B)) (num 5) (unit r) := by
  have first := pad_distance (Γ := Γ) (positiveSample r A B) (succ two) (unit r) (unit_positive r)
  have last := cross_diagonal_at r (original_decay_nonnegative_representative A B hB)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive r) first last)

/-- A norm bound of the conjugated jet at a signed node can use the
rounded box majorant without changing the original decay hypothesis. -/
theorem dominated (H D t R Q r z A B : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B)
    (original : Γ ⊢[PRAAx] realOrder constantF decayF (radiusPoint A B) (decayData R (H*Q))) :
    let p := precision H D t
    let U := unit p
    let V := scaleNumerator H p
    Γ ⊢[PRAAx] dominates z (paddedSample r ((U*U)*R) ((V*V)*Q)) := by
  intro p U V
  let a := (U*U)*R
  let b := (V*V)*Q
  let q := positiveSample r a b
  have v := (TerminalSchurGaussianScale.bounds H p hH).andE₁
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ Q (Common.one_le_mul _ _ v v) hQ
  have order : Γ ⊢[PRAAx] realOrder constantF decayF (radiusPoint A B) (decayData a b) :=
    GaussianEulerPowerChartTimeOrder.order_trans _ _ _ _ _ _ original
      (TerminalSchurGaussianMajorant.at_radius H D t R Q hH hQ)
  exact GaussianNamedPaddedMajorant.dominated_at decayF (decayData a b) z q q A B two r hB hz order
    (positive_near r a b hb) (positive_bound r a b)

#print axioms padded_distance
#print axioms dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetRows
