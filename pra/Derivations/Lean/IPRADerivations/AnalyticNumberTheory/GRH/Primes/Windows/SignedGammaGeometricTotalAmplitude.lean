import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricAmplitudeBound

/-! The geometric error for each unsigned component can be charged to
its actual total amplitude. An optional integer majorant pulls out only
the exact common scale and leaves the source sum intact. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricTotalAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPolynomialForwardDifferenceNormalization (normalized)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (budget)
open GaussianRationalReciprocal (qone)
open SignedGammaGeometricAmplitudeBound (amplitudeCap amplitude_row_cap)
open SignedGammaGeometricDifferences (samples)
open SignedGammaGeometricNormalization (naturalAmplitudeRows normalized_against_moment_total_weight)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody amplitudeNumerator geometric_component_readback)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def totalAmplitude (grid : Grid) (H : PTm 1) (f : PTm 2) (x : PTm n) : PTm n :=
  ap2 (sumF (amplitudeNumerator (geometricGrid grid H) f)) (scalarAt H x) x

/-- Use precisely the summed original integer amplitudes in the
comparison with the actual finite moment. -/
theorem normalized_against_component_total_weight (grid : Grid) (H : PTm 1) (f : PTm 2)
    (p A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hne : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (scalarAt H (fstT p)*A) B) :
    let g := geometricGrid grid H
    let x := fstT p
    let N := scalarAt H x
    let K := scalarAt grid.order x
    Γ ⊢[PRAAx] distanceBounded
      (normalized (samples (amplitudeBody g f) p N (succ K) zero) K (qsub (sndT p) qone))
      (radiusPoint (componentMoment g f N x) one)
      (totalAmplitude grid H f x*budget (N+N) (N*(N*A)) K) B := by
  intro g x N K
  let w := amplitudeNumerator g f
  have stored : Γ ⊢[PRAAx] naturalAmplitudeRows (amplitudeBody g f) w N (fstT p) := by
    ipra_enter [hi] using [naturalAmplitudeRows, amplitudeBody, w, inst2]
    exact .eqRefl _
  have near := normalized_against_moment_total_weight (amplitudeBody g f) w p N K A B D
    hB hD hu hne hstep hsmall stored
  exact distance_congr (.eqRefl _) (geometric_component_readback grid H f p)
    (.eqRefl _) (.eqRefl _) near

/-- Bounding each geometric weight by its common denominator still
leaves a single sum of source coefficients. -/
theorem total_amplitude_cap (grid : Grid) (H : PTm 1) (f : PTm 2) (x : PTm n) :
    let N := scalarAt H x
    Γ ⊢[PRAAx] le (totalAmplitude grid H f x) (amplitudeCap grid H x (ap2 (sumF f) N x)) := by
  intro N
  let w := amplitudeNumerator (geometricGrid grid H) f
  let majorant := amplitudeCap grid H (var 1) f
  let G := amplitudeCap grid H x one
  have read (i y : PTm (n+1)) : inst2 majorant i y = amplitudeCap grid H y (inst2 f i y) := by
    simp only [majorant, inst2, SignedGammaGeometricAmplitudeBound.subst_amplitudeCap,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 w (var 0) (Syn.shift x)) (inst2 majorant (var 0) (Syn.shift x))) := by
    ipra_enter [hi]
    rw [read]
    apply amplitude_row_cap grid H f (var 0) (Syn.shift x) _ ?_ (le_refl _)
    apply le_of_lt
    simpa only [N, scalarAt, Syn.shift, Syn.subst_subst] using hi
  have factors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
    inst2 majorant (var 0) (Syn.shift x) ≐ Syn.shift G*inst2 f (var 0) (Syn.shift x)) := by
    ipra_enter [hi] using [G]
    rw [read]
    simp only [amplitudeCap]
    ipra_ring
  have majorized := sum_le_params w majorant x x N rows
  have release : Γ ⊢[PRAAx] G*ap2 (sumF f) N x ≐ amplitudeCap grid H x (ap2 (sumF f) N x) := by
    dsimp [G, amplitudeCap]
    ipra_ring
  exact le_congr (.eqRefl _) ((sum_scale_bounded majorant f N G x x factors).eqTrans release) majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricTotalAmplitude
