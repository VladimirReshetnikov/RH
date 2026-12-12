import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryIntegrals

/-! Place the first disk in the right half-plane, using the exact
denominator of the physical point. The error of the three explicit
integrals is independent of that denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialVertex

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightPrincipalChart (mellin_value)
open FarRightValue (explicitPart windowSide)
open GaussianCoefficientNameBounds (unit bounded_radius_mono unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd ofGaussian)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (reciprocal bound_congr)
open MellinBridgePower (mellinPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourInitialChart (s exact_vertex)
open RHContourInitialNodes (perturbation)
open RHContourMellinExplicit (report)
open RHContourMellinExplicitCompare (cost)
open RHContourQueryIntegralClocks (profile)
open RHContourRealPath (start scale scale_positive)
open RetainedHorizontalContourGeometry (point)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem small (W E D v : PTm n) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (E*D)) (hv : Γ ⊢[PRAAx] bounded v (num 64) one) :
    Γ ⊢[PRAAx] bounded (perturbation W E D v) one one := by
  have hs := scale_positive W E D hW hE hD
  have wide : Γ ⊢[PRAAx] le (num 64) (scale W E D) := by
    ipra_le! with [room,mul_le_mul_right (E*D) hW] using [scale]
  refine bounded_radius_mono _ (num 64) _ _ _ hs (le_refl _) (by ipra_le! with [wide]) ?_
  unfold perturbation
  ipra_bound_arith with [radius_bounded one _ hs]

private theorem exponent (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐ ofGaussian z B := by
  ipra_rw [GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hB]
  ipra_gauss_eq with [hB]

theorem argument (W E D v a b j z B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (vertex : Γ ⊢[PRAAx] s W E D v ≐ point a b j (b*one))
    (hz : Γ ⊢[PRAAx] z ≐ mellinPoint a b j (b*one) b) (hd : Γ ⊢[PRAAx] B ≐ b*b) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐
      qadd (perturbation W E D v) (qnegative (radiusPoint (start W) W)) := by
  ipra_rw [hz,hd]
  refine (exponent _ _ (Common.one_le_mul _ _ hb hb)).eqTrans
    ((mellin_value a b j one hb).eqTrans ?_)
  ipra_rw [← vertex]
  ipra_gauss_eq using [s,perturbation]

variable (h : Grid) (u B : PTm 1)

def prime (N y : PTm n) := sum (nodeBody h h.logClock u B) N y

ipra_subst prime

private theorem subtract (a b q P m : PTm n)
    (near : Γ ⊢[PRAAx] distanceBounded a b P (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (qsub a q) (qsub b q) P (unit m) :=
  bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) near

theorem explicit (T L y m l p a b j C E K κ f A H w : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt h.offset y ≐ zero)
    (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (vert : Γ ⊢[PRAAx] le j (two*b))
    (physical : Γ ⊢[PRAAx] w ≐ point a b j (b*one))
    (readZ : Γ ⊢[PRAAx] scalarAt u y ≐ mellinPoint a b j (b*one) b)
    (readB : Γ ⊢[PRAAx] scalarAt B y ≐ b*b)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hK : Γ ⊢[PRAAx] bounded K A one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (pay : Γ ⊢[PRAAx] profile T L (scalarAt h.gridClock y) (scalarAt h.logClock y) m l)
    (cap : Γ ⊢[PRAAx] le T (unit L)) (hp : Γ ⊢[PRAAx] le l p)
    (tall : Γ ⊢[PRAAx] le (meshScale h y*(nodeNum h (panels h T y) y+nodeDen h y))
      (scalarAt h.source.horizon y)) :
    Γ ⊢[PRAAx] distanceBounded (report h h.logClock u B (panels h T y) y p C E K κ f)
      (windowSide K (radiusPoint C E) κ f w (prime h u B (panels h T y) y)) (cost A H) (unit m) := by
  simp only [profile] at pay
  ipra_rcases pay as ⟨room,clk,tclk,ml,late,low,fine,tail,mesh₀,mesh₁,meshLog,paid,lP⟩
  have hT := le_trans (unit_positive m) fine
  have near := RHContourMellinExplicitVertex.at_vertex h u B T L y m l p a b j C E K κ f A H
    off hT hb left right vert readZ readB hE hC hK hκ hf room clk tclk ml late low fine tail cap
    mesh₀ mesh₁ meshLog paid lP hp tall
  have target : Γ ⊢[PRAAx] explicitPart K (radiusPoint C E) κ f (point a b j (b*one)) ≐
      explicitPart K (radiusPoint C E) κ f w := by ipra_rw [physical]
  exact subtract _ _ _ _ _ (distance_congr (.eqRefl _) target (.eqRefl _) (.eqRefl _) near)

#print axioms small
#print axioms argument
#print axioms explicit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialVertex
