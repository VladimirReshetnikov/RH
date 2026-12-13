import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakFilter

/-! A pair of small windows is incompatible with the center term floor. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds (lower product_lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product bound_congr)
open MetricTactics (distance_zero_of_bounded bounded_of_distance_zero bounded_sum_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem small_main (A w x : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hw : Γ ⊢[PRAAx] bounded w one (num 128*A))
    (hx : Γ ⊢[PRAAx] distanceBounded w x (num 4) (num 7*A)) :
    Γ ⊢[PRAAx] bounded x (num 75) (num 128*A) := by
  have h := Common.one_le_mul (num 128) _ (by ipra_le!) hA
  have near := distance_radius_mono _ _ _ _ (num 74) _ (Common.one_le_mul _ _ (by ipra_le!) hA)
    h (by ipra_le!) hx
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_of_distance_zero h
    (distance_triangle_same _ _ _ _ _ _ h (distance_symmetric _ _ _ _ h near) (distance_zero_of_bounded h hw)))

theorem contradiction (A x y w v z r : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (floor : Γ ⊢[PRAAx] lower x (num 21) (num 32*A))
    (first : Γ ⊢[PRAAx] distanceBounded w (qadd x y) (num 4) (num 7*A))
    (second : Γ ⊢[PRAAx] distanceBounded v z (num 4) (num 7*A))
    (rot : Γ ⊢[PRAAx] bounded r (num 65) (num 64))
    (filter : Γ ⊢[PRAAx] distanceBounded (qmul r z) (qsub x y) one (num 128*A))
    (hw : Γ ⊢[PRAAx] bounded w one (num 128*A))
    (hv : Γ ⊢[PRAAx] bounded v one (num 128*A)) :
    Γ ⊢[PRAAx] le one zero := by
  have h := Common.one_le_mul (num 128) _ (by ipra_le!) hA
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := by ipra_le!
  have h32 := Common.one_le_mul (num 32) _ (by ipra_le!) hA
  have rotated := bounded_radius_mono _ _ _ (num 77) _ (Common.one_le_mul _ _ h64 h) h (by ipra_le!)
    (bounded_product _ _ _ _ _ _ h64 h rot (small_main A v z hA hv second))
  have diff := bounded_of_distance_zero h (distance_triangle_same _ _ _ _ _ _ h
    (distance_symmetric _ _ _ _ h filter) (distance_zero_of_bounded h rotated))
  have upper := bounded_sum_same h (small_main A w _ hA hw first) diff
  have doubled := product_lower (radiusPoint two one) x two one _ _ (le_refl _) h32
    (TerminalVacuumJacobiSigmaPhaseFloor.radius_floor two one (le_refl _)) floor
  have eq : Γ ⊢[PRAAx] qmul (radiusPoint two one) x ≐ qadd (qadd x y) (qsub x y) := by
    ipra_gauss_eq using [radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have bad := GaussianRationalLowerOrder.lower_upper_order _ _ _ _ _ (Common.one_le_mul _ _ (le_refl _) h32)
    h (lower_congr eq (.eqRefl _) (.eqRefl _) doubled) upper
  ipra_le sl bad + 480*sl hA + 479

#print axioms contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakGap
