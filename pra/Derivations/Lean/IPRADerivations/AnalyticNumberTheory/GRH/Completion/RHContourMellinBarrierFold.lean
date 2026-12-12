import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourBarrierRebase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinBarrierChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainComparison
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianPointwiseDistanceSearch

/-! The literal barrier quadrature agrees with the pure Mellin fold
after adding its rational exponent at each original node. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinBarrierFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse separated)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticBounds (natCode)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (mesh_ends_at_cutoff panels)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderMellinPowerSum (data panelBody panel_body_at quadrature)
open PrimeRemainderMellinStrictRight (gap)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open RationalArgmin (rationalLE)
open RHContourMellinBarrierChart (numerator read_coefficient)
open RHContourMellinExplicit (bar bar_at barData)
open RHContourMellinPlainComparison (quadrature_against_inverse)
open RHContourMellinPrimitiveUnit (meshCost)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rebased (g : Grid) (p z B : PTm 1) (T x t k C E m : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) (hT : Γ ⊢[PRAAx] le one T)
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) :
    let D := nodeDen g x
    let N := panels g T x
    let P := scalarAt p x
    let Z := scalarAt z x
    let B' := scalarAt B x
    let S := B'*E
    let W := shifted (numerator Z B' C E) S
    (Γ ⊢[PRAAx] le m P) → (Γ ⊢[PRAAx] le m t) → (Γ ⊢[PRAAx] le m k) →
    (Γ ⊢[PRAAx] rationalLE (fstT (coefficient (shifted Z B') B')) (natCode zero)) →
    (Γ ⊢[PRAAx] distanceBounded (sum (bar g p z B) N (barData x t C E))
      (quadrature k W S D D N) (T*num 14) (unit m)) := by
  intro D N P Z B' S W hp ht hk low
  let F := bar g p z B
  let L := barData x t C E
  let V := data k W S D D
  let U := unit m
  let i := counterexample F panelBody N L V (one*num 14) (D*U)
  let Δ := lt i N :: Γ
  let a := nodeNum g i x
  have hD := unit_positive (Γ := Γ) (scalarAt g.gridClock x)
  have hU := unit_positive (Γ := Γ) m
  have hDU := positive_product _ _ hD hU
  have ha : Δ ⊢[PRAAx] le D a := le_add_right _ _
  have read : Δ ⊢[PRAAx] a ≐ D+i := congrAdd (.eqRefl _) ((congrAdd off.wk (.eqRefl _)).eqTrans (zero_add _))
  have row := RHContourBarrierRebase.rebase P t k m Z B' W S a D (monus E C) E hD.wk ha hE.wk hB.wk
    hp.wk ht.wk hk.wk low.wk (read_coefficient Z B' C E hB.wk hE.wk)
  have left := bar_at (Γ := Δ) g p z B i x t C E
  have right : Δ ⊢[PRAAx] inst2 panelBody i V ≐ panel k W S a D :=
    (panel_body_at k W S D D i).eqTrans (by
      ipra_congr (panel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl k,.eqRefl W,.eqRefl S,read.eqSymm,.eqRefl D] using [panel,point])
  have scaled := distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hD.wk hU.wk (radius_bounded one D hD.wk) row)
  have total := sum_distance_of_counterexample F panelBody N L V (one*num 14) (D*U) hDU scaled
  have geom := mesh_ends_at_cutoff g T x hT
  have count : Γ ⊢[PRAAx] le N (T*D) := le_trans (le_add_left _ _) (le_congr geom.eqSymm (.eqRefl _) (le_refl _))
  have paid : Γ ⊢[PRAAx] le ((N*(one*num 14))*U) ((T*num 14)*(D*U)) := by
    ipra_le (14*𝔞 U)*sl count
  exact distance_radius_mono _ _ _ _ _ _ hDU hU paid total

theorem against_inverse (g : Grid) (p z B : PTm 1) (T R x t k C E m l : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) :
    let D := nodeDen g x
    let N := panels g T x
    let v := scalarAt g.gridClock x
    let P := scalarAt p x
    let Z := scalarAt z x
    let B' := scalarAt B x
    let S := B'*E
    let W₀ := numerator Z B' C E
    let W := shifted W₀ S
    (Γ ⊢[PRAAx] le l P) → (Γ ⊢[PRAAx] le l t) → (Γ ⊢[PRAAx] le l k) →
    (Γ ⊢[PRAAx] rationalLE (fstT (coefficient (shifted Z B') B')) (natCode zero)) →
    (Γ ⊢[PRAAx] le (T*num 14*unit m) (unit l)) →
    (Γ ⊢[PRAAx] separated W S) → (Γ ⊢[PRAAx] bounded (inverse W S) one one) →
    (Γ ⊢[PRAAx] source (shifted W S) R S one) → (Γ ⊢[PRAAx] gap W₀ S one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) k) →
    (Γ ⊢[PRAAx] le (meshCost R T*unit m) D) → (Γ ⊢[PRAAx] le (unit m) T) →
    (Γ ⊢[PRAAx] le T (unit k)) → (Γ ⊢[PRAAx] le m k) →
    (Γ ⊢[PRAAx] distanceBounded (sum (bar g p z B) N (barData x t C E))
      (qnegative (inverse W S)) (num 11) (unit m)) := by
  intro D N v P Z B' S W₀ W hp ht hk neg paid sep inv src margin room clock mesh fine late low
  have hU := unit_positive (Γ := Γ) m
  have first := distance_radius_mono _ _ _ _ one (unit m) (unit_positive l) hU
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) (rebased g p z B T x t k C E l off hT hE hB hp ht hk neg)
  have next := quadrature_against_inverse k W₀ S T R N v m hT hR (mesh_ends_at_cutoff g T x hT)
    sep inv src margin room clock mesh fine late low
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU first next)

#print axioms rebased
#print axioms against_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinBarrierFold
