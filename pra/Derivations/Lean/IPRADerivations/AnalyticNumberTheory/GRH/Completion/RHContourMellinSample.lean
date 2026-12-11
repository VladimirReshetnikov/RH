import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRoundedSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightValue

/-! Combine the errors of the determinant, the three explicit
integrals, and the polynomial at the same finite grid. The prime
quadrature is common to both sides and cancels exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSample

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightValue (explicitPart windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourChartPoles (pole)
open RHContourLaplaceSeed (denominator denominator_positive)
open RHContourMellinExplicit (explicit report)
open RHContourRoundedSeed (sample)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (J H f p : PTm n) := num 4*denominator J H f (succ p)

ipra_subst demand

private theorem combine (x y e q v A B D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (paid : Γ ⊢[PRAAx] le ((A+B)*(num 4*D)) (unit m))
    (model : Γ ⊢[PRAAx] distanceBounded x (qsub y q) A (unit m))
    (parts : Γ ⊢[PRAAx] distanceBounded e y B (unit m))
    (raw : Γ ⊢[PRAAx] distanceBounded v (qsub e q) one (num 4*D)) :
    Γ ⊢[PRAAx] distanceBounded x v one D := by
  have h4 : Γ ⊢[PRAAx] le one (num 4*D) := by ipra_pos with [hD]
  have hm := unit_positive (Γ := Γ) m
  have common : Γ ⊢[PRAAx] distanceBounded (qsub y q) (qsub e q) B (unit m) :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hm parts)
  have near := distance_radius_mono _ _ _ _ one _ hm h4
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) (distance_triangle_same _ _ _ _ _ _ hm model common)
  ipra_metric_chain [near,distance_symmetric _ _ _ _ h4 raw]

theorem at_vertex (g : Grid) (t u B : PTm 1)
    (J H Pw K C E κ f Ru Rt p z N x k A T m : PTm n) :
    let r0 := chartOrigin J
    let rb := pole J C E
    let s := chartPoint r0 z
    let β := chartPole r0 rb
    let Q := sum (nodeBody g t u B) N x
    (Γ ⊢[PRAAx] le ((A+T)*demand J H f p) (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt z)
      (windowSide K β κ f s Q) A (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded (explicit g t u B N x k C E K κ f)
      (explicitPart K β κ f s) T (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate Pw z) (report g t u B N x k C E K κ f)
      one (demand J H f p)) →
    (Γ ⊢[PRAAx] sample J H Pw K C E κ f Ru Rt p z) := by
  intro r0 rb s β Q paid model parts raw
  exact combine _ _ _ Q _ A T _ m (denominator_positive _ _ _ _) paid model parts raw

#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSample
