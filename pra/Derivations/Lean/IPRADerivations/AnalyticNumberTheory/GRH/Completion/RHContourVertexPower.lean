import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourEnvelope

/-! On the rounded seed mesh the named Mellin power uses exactly
the exponent of the polynomial. The physical point has norm at
most six, independently of the denominator of the vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourVertexPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq_code)
open FarRightPrincipalChart (mellin_value chart_vertex_point)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (reversed_difference)
open GaussianRationalHorner (ofGaussian ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open MellinBridgePower (mellinPoint)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourEnvelope (size)
open RHContourWindowCosts (baseCap radius)
open RetainedHorizontalContourGeometry (point)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem point_bound (a b j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*b)) :
    Γ ⊢[PRAAx] bounded (point a b j (b*one)) (num 6) one := by
  unfold point
  refine bounded_of_cleared _ _ _ _ _ hb (le_refl _) (ofGaussian_represents _ _ hb) ?_
  ipra_le (3*𝔞 b+𝔞 a)*sl ha+(2*𝔞 b+𝔞 j)*sl hj+22*𝔞 b*𝔞 b+2*𝔞 j*𝔞 b using
    (rw [normSq_code]; simp only [ZT.toZ,ZT.ofNat]; (try ipra_simps); ring)

private theorem exponent (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐ ofGaussian z B := by
  ipra_rw [GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hB]
  ipra_gauss_eq with [hB]

theorem coefficient_at (J H a b j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*b)) :
    Γ ⊢[PRAAx] coefficient (shifted (mellinPoint a b j (b*one) b) (b*b)) (b*b) ≐
        qsub (chartOrigin J) (centeredVertex J b one a j) ⋏
      bounded (qsub (chartOrigin J) (centeredVertex J b one a j)) (size J H) one := by
  have e : Γ ⊢[PRAAx] qnegative (point a b j (b*one)) ≐
      qsub (chartOrigin J) (centeredVertex J b one a j) := by
    ipra_rw [← chart_vertex_point J a b j one hb]
    exact reversed_difference _ _
  have h := bounded_negative _ _ _ (le_refl _) (point_bound a b j hb ha hj)
  exact .andI ((exponent _ _ (Common.one_le_mul _ _ hb hb)).eqTrans
      ((mellin_value a b j one hb).eqTrans e))
    (bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _) (by ipra_le! using [size,radius,baseCap])
      (bound_congr e (.eqRefl _) (.eqRefl _) h))

#print axioms point_bound
#print axioms coefficient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourVertexPower
