import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealReportBand

/-! Extend the selected report's separation to the short interval
from two to the initial real centre. The shift consumes at most
half of the distance to the twisted roots at two. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportExtension

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qsub_congr)
open JoinNoGoOrder (lower_mono)
open RHContourChartPoles (pole)
open RHContourRealCentre (point index denominator)
open RHContourRealPath (steps)
open RHContourRealPoleClearance (physical)
open RHContourRealReportBand (report abscissa at_pole at_node)
open TubeMarksNodes (factorsApart)
open TwistThetaReportClearance (scale)
open VerticalSchemaLists (apart_mono)
open WeightedContourRH (chartOrigin chart_point_centered)

open private positive_radius_difference from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem move (R x y F : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (small : Γ ⊢[PRAAx] bounded (qsub x y) one (two*F))
    (far : Γ ⊢[PRAAx] factorsApart R y one F) :
    Γ ⊢[PRAAx] factorsApart R x one (two*F) := by
  ipra_enter [hi] with [hF,small,far] using [TubeMarksNodes.subst_factorsApart]
  ipra_scope i sh Δ shifting [F,R,x,y]
  have den : Δ ⊢[PRAAx] le one (two*F') := Common.one_le_mul _ _ Common.one_le_two hF
  let a := entry R' i
  refine lower_after_error (qsub y' a) (qsub x' a) one one (two*F') (le_refl _) den
    (lower_mono (qsub y' a) one F' (one+one) (two*F') hF den (TubeMarksNodes.factor_at _ _ _ _ _ far hi) (by ipra_le!)) ?_
  have cancel : Δ ⊢[PRAAx] qnegative (qsub x' y') ≐ qsub (qsub y' a) (qsub x' a) := by ipra_gauss_eq
  exact bound_congr cancel (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ den small)

theorem right (J W E D t F : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (room : Γ ⊢[PRAAx] le (two*F) W)
    (high : Γ ⊢[PRAAx] le (two*denominator W E D) (abscissa W E D t)) :
    Γ ⊢[PRAAx] bounded (qsub (point J W E D t) (pole J two one)) one (two*F) := by
  let V := denominator W E D
  let a := abscissa W E D t
  let r := chartOrigin J
  let z := point J W E D t
  let y := pole J two one
  have den : Γ ⊢[PRAAx] le one (two*F) := by ipra_pos
  have hW := le_trans den room
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ Common.one_le_two (RHContourRealPath.scale_positive W E D hW hE hD)
  have order : Γ ⊢[PRAAx] le (two*V) (a*one) := by ipra_le! with [high] using [a,V]
  let gap := monus (a*one) (two*V)
  have eq : Γ ⊢[PRAAx] qsub z y ≐ radiusPoint gap (V*one) := by
    have cancel : Γ ⊢[PRAAx] qsub z y ≐ qsub (qsub z r) (qsub y r) := by ipra_gauss_eq
    exact cancel.eqTrans ((qsub_congr (physical J W E D t hW hE hD)
      (chart_point_centered J two one zero zero (le_refl _))).eqTrans
        (positive_radius_difference a V two one hV (le_refl _) order))
  have u : Γ ⊢[PRAAx] le gap (two*E*D) := by
    have top : Γ ⊢[PRAAx] le (a*one) (two*V+two*E*D) := by
      have short : Γ ⊢[PRAAx] le a (index W E D) := Common.monus_le_self _ _
      ipra_le! with [short] using [V,index,denominator,RHContourRealPath.scale,RHContourRealPath.start]
    have split : Γ ⊢[PRAAx] a*one ≐ two*V+gap := eq_add_of_le order
    ipra_le! with [split,top]
  have pos := Common.one_le_mul _ _ hV (le_refl _)
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ pos den
    (by ipra_le! with [Common.mul_le_mul u room] using [V,denominator,RHContourRealPath.scale])
    (radius_bounded gap (V*one) pos))

theorem clear (q d Q J L H B ks k W C E D t F : PTm n)
    (src : Γ ⊢[PRAAx] report q d Q J L H B ks k)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) (hC : Γ ⊢[PRAAx] le C E)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*(two*E)) ((num 16*L)*(two*C+one)))
    (ht : Γ ⊢[PRAAx] le t (steps W C E D))
    (room : Γ ⊢[PRAAx] le (two*scale q d J B) W)
    (wide : Γ ⊢[PRAAx] le (two*scale q d J B) F) :
    Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) (point J W E D t) one F := by
  have hL : Γ ⊢[PRAAx] le one L := src.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hB : Γ ⊢[PRAAx] le one B := src.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hS := TwistThetaReportClearance.scale_positive q d J B hB
  have h2 := Common.one_le_mul _ _ Common.one_le_two hS
  refine apart_mono _ _ _ _ _ _ h2 (le_trans h2 wide) (mul_le_mul_left one wide) ?_
  ipra_rcases le_total (abscissa W E D t) (two*denominator W E D) as low | high
    with [src,hE,hD,hC,cut,ht,room,hL,hS,h2]
  · exact apart_mono _ _ _ _ _ _ hS h2 (by ipra_le!)
      (at_node q d Q J L H B ks k W C E D t src (le_trans h2 room) hE hD hC cut ht low).andE₁
  · have atTwo := at_pole q d Q J L H B ks k two one src (le_refl _) (by ipra_le! with [hL])
      (by ipra_le!)
    exact move _ _ _ _ hS (right J W E D t _ hE hD hS room high) atTwo.andE₁

#print axioms move
#print axioms right
#print axioms clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportExtension
