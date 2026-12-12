import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialVertex

/-! Uniform estimate against the actual prime transform over the
whole initial disk. The Taylor comparison uses a later precision
than the explicit integrals, to pay for the sum over all panels. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialWindow

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open MellinBridgePower (mellinPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourInitialChart (s a b j exact_vertex)
open RHContourInitialReport (report_at unchanged)
open RHContourInitialSplit (table)
open RHContourInitialVertex (prime small argument)
open RHContourMellinExplicitCompare (cost)
open RHContourMellinGrid (ready)
open RHContourMellinWindow (weightBody data)
open RHContourQueryIntegralClocks (profile)
open RHContourRealBound (path)
open RHContourRealIndex (indexed)
open RHContourRealShares (rows)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g h : Grid) (r u B : PTm 1)

theorem window_at (x y₀ y T L d m l k p W C E D K κ f R A H v : PTm n) :
    let N := panels h T y
    let a₀ := a W E D v
    let b₀ := b W E D v
    let j₀ := j W E D v
    (Γ ⊢[PRAAx] path g x W C E D) →
    (Γ ⊢[PRAAx] le two W) → (Γ ⊢[PRAAx] le (num 128) (E*D)) →
    (Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y) →
    (Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) → (Γ ⊢[PRAAx] scalarAt h.offset y ≐ zero) →
    (Γ ⊢[PRAAx] scalarAt r x ≐ data y₀ p C E K κ f) →
    (Γ ⊢[PRAAx] RHContourQuery.same h y₀ y) →
    (Γ ⊢[PRAAx] bounded v (num 64) one) →
    (Γ ⊢[PRAAx] scalarAt u y ≐ mellinPoint a₀ b₀ j₀ (b₀*one) b₀) →
    (Γ ⊢[PRAAx] scalarAt B y ≐ b₀*b₀) →
    (Γ ⊢[PRAAx] ready g N x d one L k) →
    (Γ ⊢[PRAAx] le k (scalarAt g.kernelClock x)) →
    (Γ ⊢[PRAAx] le k (scalarAt h.logClock y)) →
    (Γ ⊢[PRAAx] rows h N y p C E K κ f R) →
    (Γ ⊢[PRAAx] le ((N*(R*RHContourInitialProduct.cost one L))*unit m) (nodeDen h y*unit k)) →
    (Γ ⊢[PRAAx] bounded K A one) → (Γ ⊢[PRAAx] bounded κ H one) →
    (Γ ⊢[PRAAx] bounded (reciprocal f) one one) →
    (Γ ⊢[PRAAx] profile T L (scalarAt h.gridClock y) (scalarAt h.logClock y) m l) →
    (Γ ⊢[PRAAx] le T (unit L)) → (Γ ⊢[PRAAx] le l p) →
    (Γ ⊢[PRAAx] le (meshScale h y*(nodeNum h N y+nodeDen h y)) (scalarAt h.source.horizon y)) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate (table g (indexed (weightBody h) r) d N x) v)
      (windowSide K (radiusPoint C E) κ f (s W E D v) (prime h u B N y)) (one+cost A H) (unit m)) := by
  intro N a₀ b₀ j₀ route hW room same off₀ off payload fixed hv readZ readB grid kp kt boundedRows
    budget hK hκ hf pay cap hp tall
  have hE := route.andE₂.andE₁
  have hD := route.andE₂.andE₂.andE₁
  have hC := route.andE₂.andE₂.andE₂.andE₁
  ipra_rcases exact_vertex W E D v hW hE hD room hv as ⟨vertex,hb,left,right,vert⟩
  have physical := argument W E D v a₀ b₀ j₀ _ _ hb vertex readZ readB
  have shift := small W E D v route.andE₁ hE hD room hv
  have raw := report_at g h r u B N x y₀ y d one L k p W C E D K κ f R v route same
    (off₀.eqTrans off.eqSymm) payload fixed grid kp kt shift physical boundedRows
  have hu := unit_positive (Γ := Γ) m
  have near := distance_radius_mono _ _ _ _ one (unit m)
    (Common.one_le_mul _ _ (unit_positive _) (unit_positive k)) hu
    (le_congr (.eqRefl _) (one_mul _).eqSymm budget) raw
  have parts := RHContourInitialVertex.explicit h u B T L y m l p a₀ b₀ j₀ C E K κ f A H _
    off hb left right vert vertex readZ readB hE hC hK hκ hf pay cap hp tall
  exact distance_triangle_same _ _ _ _ _ _ hu near parts

theorem window (x y T L d m l k p W C E D K κ f R A H v : PTm n) :
    let N := panels h T y
    let a₀ := a W E D v
    let b₀ := b W E D v
    let j₀ := j W E D v
    (Γ ⊢[PRAAx] path g x W C E D) →
    (Γ ⊢[PRAAx] le two W) → (Γ ⊢[PRAAx] le (num 128) (E*D)) →
    (Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y) →
    (Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) → (Γ ⊢[PRAAx] scalarAt h.offset y ≐ zero) →
    (Γ ⊢[PRAAx] scalarAt r x ≐ data y p C E K κ f) →
    (Γ ⊢[PRAAx] bounded v (num 64) one) →
    (Γ ⊢[PRAAx] scalarAt u y ≐ mellinPoint a₀ b₀ j₀ (b₀*one) b₀) →
    (Γ ⊢[PRAAx] scalarAt B y ≐ b₀*b₀) →
    (Γ ⊢[PRAAx] ready g N x d one L k) →
    (Γ ⊢[PRAAx] le k (scalarAt g.kernelClock x)) →
    (Γ ⊢[PRAAx] le k (scalarAt h.logClock y)) →
    (Γ ⊢[PRAAx] rows h N y p C E K κ f R) →
    (Γ ⊢[PRAAx] le ((N*(R*RHContourInitialProduct.cost one L))*unit m) (nodeDen h y*unit k)) →
    (Γ ⊢[PRAAx] bounded K A one) → (Γ ⊢[PRAAx] bounded κ H one) →
    (Γ ⊢[PRAAx] bounded (reciprocal f) one one) →
    (Γ ⊢[PRAAx] profile T L (scalarAt h.gridClock y) (scalarAt h.logClock y) m l) →
    (Γ ⊢[PRAAx] le T (unit L)) → (Γ ⊢[PRAAx] le l p) →
    (Γ ⊢[PRAAx] le (meshScale h y*(nodeNum h N y+nodeDen h y)) (scalarAt h.source.horizon y)) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate (table g (indexed (weightBody h) r) d N x) v)
      (windowSide K (radiusPoint C E) κ f (s W E D v) (prime h u B N y)) (one+cost A H) (unit m)) := by
  intro N a₀ b₀ j₀ route hW room same off₀ off payload
  exact window_at g h r u B x y y T L d m l k p W C E D K κ f R A H v
    route hW room same off₀ off payload (unchanged h y)

#print axioms window_at
#print axioms window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialWindow
