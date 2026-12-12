import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightAtomBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesTerm

/-! Exact coordinates and root clearance on the initial real chart.
The disk and its rounded image each use at most half the clearance
available at the centre. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskPoint

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightPrincipalChart (chart_vertex_point point_lower)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left qone)
open GaussianRationalSyntheticDivision (qsub_congr)
open KernelNodesTerm (radius_rescale)
open PoleSumChart (polarApart)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourInitialChart (s exact_vertex)
open RHContourInitialRootChange (translate)
open RHContourInitialRound (column row rounded_vertex)
open RHContourInitialVariation (apart rate)
open RHContourRealCentre (point direction denominator index direction_bound)
open RHContourRealPath (start scale scale_positive)
open RHContourRightAtomBound (shifted_point_lower_one)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exactPoint (J W E D v : PTm n) :=
  qadd (point J W E D zero) (qmul (direction W E D) v)

def roundedPoint (J W E D v R : PTm n) :=
  centeredVertex J R one (column W E D v R) (row W E D v R)

def cost (Ru Rt F : PTm n) := num 8*F+rate Ru Rt (two*F)

ipra_subst exactPoint [direction]
ipra_subst roundedPoint [ChangedLevelGridMesh.subst_centeredVertex]
ipra_subst cost

theorem chart_at (J W E D v : PTm n) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] chartPoint (chartOrigin J) (exactPoint J W E D v) ≐ s W E D v := by
  let B := denominator W E D
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hW,hE,hD] using [B,denominator,scale]
  have base : Γ ⊢[PRAAx] chartPoint (chartOrigin J) (point J W E D zero) ≐
      radiusPoint (start W) W := by
    refine (chart_vertex_point J _ B zero zero hB).eqTrans ?_
    ipra_rw [mul_zero B]
    refine (radius_congr (monus_zero _) (show Γ ⊢[PRAAx] B ≐ W*(two*E*D) by
      unfold B denominator scale
      ipra_ring)).eqTrans ?_
    exact radius_rescale (start W) W (two*E*D) hW (by ipra_pos with [hE,hD])
  refine Prf.eqTrans ?_ (qsub_congr base (.eqRefl _))
  ipra_gauss_eq using [chartPoint,exactPoint,direction]

private theorem shifted (R c z F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] factorsApart R c one F)
    (near : Γ ⊢[PRAAx] distanceBounded c z one (two*F)) :
    Γ ⊢[PRAAx] factorsApart R z one (two*F) := by
  ipra_enter [hi] with [hF,far,near] using [subst_factorsApart]
  have h := Common.one_le_mul _ _ Common.one_le_two hF
  exact lower_after_error _ _ _ _ _ (le_refl _) h
    (lower_weaken _ _ _ _ _ h hF (by ipra_le!) (factor_at _ _ _ _ _ far hi))
    (translate _ _ _ _ _ near)

private theorem separated (Ru Rt r c z F a b j : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a)
    (read : Γ ⊢[PRAAx] chartPoint r z ≐ RetainedHorizontalContourGeometry.point a b j (b*one))
    (hu : Γ ⊢[PRAAx] factorsApart Ru c one F) (ht : Γ ⊢[PRAAx] factorsApart Rt c one F)
    (near : Γ ⊢[PRAAx] distanceBounded c z one (two*F)) :
    Γ ⊢[PRAAx] apart Ru Rt r z (two*F) := by
  have h := Common.one_le_mul _ _ Common.one_le_two hF
  have far₀ := point_lower a b j (b*one) hb (le_trans (by ipra_le!) left)
  have far₁ := shifted_point_lower_one a b j (b*one) hb left
  exact .andI (shifted Ru c z F hF hu near) (.andI (shifted Rt c z F hF ht near)
    (.andI (lower_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (lower_weaken _ _ _ _ _ h (le_refl _) (by ipra_le! with [h]) far₀))
      (lower_congr (qsub_congr read.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
        (lower_weaken _ _ _ _ _ h (le_refl _) (by ipra_le! with [h]) far₁))))

theorem coordinates (J W E D v R Ru Rt F m : PTm n)
    (hW : Γ ⊢[PRAAx] le two W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (E*D)) (hv : Γ ⊢[PRAAx] bounded v (num 64) one)
    (hR : Γ ⊢[PRAAx] le one R) (hF : Γ ⊢[PRAAx] le one F)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W E D))
    (pay : Γ ⊢[PRAAx] le (cost Ru Rt F*unit m) R)
    (hu : Γ ⊢[PRAAx] factorsApart Ru (point J W E D zero) one F)
    (ht : Γ ⊢[PRAAx] factorsApart Rt (point J W E D zero) one F) :
    let x := exactPoint J W E D v
    let y := roundedPoint J W E D v R
    let r := chartOrigin J
    Γ ⊢[PRAAx] distanceBounded x y two R ⋏ apart Ru Rt r x (two*F) ⋏ apart Ru Rt r y (two*F) := by
  intro x y r
  let c := point J W E D zero
  have hw := le_trans Common.one_le_two hW
  have hS := scale_positive W E D hw hE hD
  have h₄ : Γ ⊢[PRAAx] le one (num 4*F) := by ipra_pos with [hF]
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hF
  ipra_rcases exact_vertex W E D v hW hE hD room hv as ⟨e,hb,hl,_⟩
  ipra_rcases rounded_vertex W E D v R hW hE hD room hv hR as ⟨left,_,_,dist⟩
  have read := chart_at J W E D v hw hE hD
  have read' := chart_vertex_point J (column W E D v R) R (row W E D v R) one hR
  have close : Γ ⊢[PRAAx] distanceBounded x y two R :=
    bound_congr (show Γ ⊢[PRAAx] qsub (chartPoint r x) (chartPoint r y) ≐ qsub x y by
      ipra_gauss_eq using [chartPoint]) (.eqRefl _) (.eqRefl _)
      (distance_congr read.eqSymm read'.eqSymm (.eqRefl _) (.eqRefl _) dist)
  have step : Γ ⊢[PRAAx] distanceBounded c x one (num 4*F) := by
    apply distance_symmetric _ _ _ _ h₄
    refine distance_radius_mono _ _ (num 64*one) _ _ _ hS h₄ (by ipra_le! with [wide]) ?_
    have mv := bounded_product_one_left hS hv (direction_bound W E D hw hE hD)
    exact bound_congr (by ipra_gauss_eq using [x,exactPoint,c]) (.eqRefl _) (.eqRefl _) mv
  have h8 : Γ ⊢[PRAAx] le (num 8*F) R := by
    exact le_trans (by ipra_le! with [mul_le_mul_left (num 8*F) (unit_positive m)] using [cost]) pay
  have tiny := distance_radius_mono _ _ _ _ one _ hR h₄ (by ipra_le! with [h8]) close
  have cx := distance_radius_mono _ _ _ _ one _ h₄ h₂ (by ipra_le!) step
  have cy := distance_radius_mono _ _ _ _ one _ h₄ h₂ (by ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ h₄ step tiny)
  exact .andI close (.andI (separated _ _ _ _ _ _ _ _ _ hF hb hl (read.eqTrans e) hu ht cx)
    (separated _ _ _ _ _ _ _ _ _ hF hR left read' hu ht cy))

#print axioms chart_at
#print axioms coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskPoint
