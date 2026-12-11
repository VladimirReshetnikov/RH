import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWeightLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainExit

/-! Recover the four unweighted side estimates from a single pointwise
statement in the form produced by the agreement chain. The fixed loss of
eight is valid for every positive refinement, including refinements chosen
after the window has been constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWeightedNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainExit (cancel_weight)
open ContourJoinNodeClear (onContour subst_onContour node_clear)
open ContourJoinNonvanishing (bottom_on top_on right_on left_on left_le_right)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone reciprocal)
open ModelGermWeighted (weightedSum subst_weightedSum)
open RetainedHorizontalContourGeometry (centered subst_centered rowCount subst_rowCount)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RHContourChartPoles (origin unit_point)
open RHContourWeightLower (weight_lower)
open WeightedContourNode (chartModel chart_weighted_model windowTable subst_windowTable
  window_table_evaluation)
open WeightedContourRH (chartOrigin subst_chartOrigin)
open WeightedContourSides (chartAgreeH chartAgreeV)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The approximation at any one physical node. -/
def near (J K rb κ f Ru Rt Pw d D z : PTm n) : Fm PTm n :=
  distanceBounded (evaluate (windowTable Pw d f (chartOrigin J)) z)
    (weightedSum K rb κ f (chartOrigin J) Ru Rt z) one (num 8*D)

ipra_subst near

def atColumn (J S X U A K rb κ f Ru Rt Pw d D x : PTm n) : Fm PTm n :=
  .all (onContour (Syn.shift A) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift x) (var 0) ⟶
    near (Syn.shift J) (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift Ru)
      (Syn.shift Rt) (Syn.shift Pw) (Syn.shift d) (Syn.shift D)
      (centered (Syn.shift J) (Syn.shift x) (Syn.shift A*Syn.shift S)
        (var 0) (Syn.shift A*Syn.shift U)))

ipra_subst atColumn [Syn.shift_subst,Syn.subst_shift]

def allNodes (J S X U A K rb κ f Ru Rt Pw d D : PTm n) : Fm PTm n :=
  .all (atColumn (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift A)
    (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift Ru) (Syn.shift Rt)
    (Syn.shift Pw) (Syn.shift d) (Syn.shift D) (var 0))

ipra_subst allNodes [Syn.shift_subst,Syn.subst_shift]

/-- All points on all refinements. Neither the error nor the choice of
table needs to depend on the eventual integration mesh. -/
def uniform (J S X U K rb κ f Ru Rt Pw d D : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ allNodes (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
    (var 0) (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift Ru)
    (Syn.shift Rt) (Syn.shift Pw) (Syn.shift d) (Syn.shift D))

ipra_subst uniform [Syn.shift_subst,Syn.subst_shift]

theorem at_mesh (J S X U A K rb κ f Ru Rt Pw d D : PTm n)
    (all : Γ ⊢[PRAAx] uniform J S X U K rb κ f Ru Rt Pw d D)
    (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] allNodes J S X U A K rb κ f Ru Rt Pw d D := by
  ipra_elim all at A with [hA] using [uniform]

theorem at_node (J S X U A K rb κ f Ru Rt Pw d D x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (pos : Γ ⊢[PRAAx] le one X) (hX : Γ ⊢[PRAAx] lt X S)
    (left : Γ ⊢[PRAAx] le S (two*X)) (right : Γ ⊢[PRAAx] le (num 4*X) (num 3*S))
    (hU : Γ ⊢[PRAAx] le S U) (miss : Γ ⊢[PRAAx] crossingBit J S X U rb ≐ zero)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) (fl : Γ ⊢[PRAAx] lower f one one)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hD : Γ ⊢[PRAAx] le one D)
    (nodes : Γ ⊢[PRAAx] allNodes J S X U A K rb κ f Ru Rt Pw d D)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    let z := centered J x (A*S) j (A*U)
    Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f (chartOrigin J) Ru Rt z) (evaluate Pw z) one D := by
  intro z
  ipra_specialize nodes at x as column using [allNodes]
  ipra_specialize column at j as approx with [on] using [atColumn]
  have eq := chart_weighted_model K rb κ f (chartOrigin J) Ru Rt z hf
    (node_clear J S X U _ A x j hS hA (.orI₁ (origin _ _ _ _ pos)) on)
    (node_clear J S X U _ A x j hS hA (.orI₂ (unit_point _ _ _ _ hX (le_trans hS hU))) on)
    (node_clear J S X U rb A x j hS hA (.orI₁ miss) on)
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_pos
  have den := Common.one_le_mul _ _ h8 hD
  have link := (window_table_evaluation Pw d f (chartOrigin J) z hP).eqTrans
    (qmul_commutative _ _)
  exact distance_radius_mono _ _ _ _ _ _ den hD (by ipra_le!)
    (cancel_weight _ _ _ _ zero _ _ den h8 (weight_lower f J A S X U x j fl hS hA left right hU on)
      (distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _) approx)
      (distance_congr (.eqRefl _) link (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ den)))

/-- Specialize the single proof at the nodes enumerated on each side. -/
theorem sides (J S X U A K rb κ f Ru Rt Pw d D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (pos : Γ ⊢[PRAAx] le one X) (hX : Γ ⊢[PRAAx] lt X S)
    (left : Γ ⊢[PRAAx] le S (two*X)) (right : Γ ⊢[PRAAx] le (num 4*X) (num 3*S))
    (hU : Γ ⊢[PRAAx] le S U) (miss : Γ ⊢[PRAAx] crossingBit J S X U rb ≐ zero)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) (fl : Γ ⊢[PRAAx] lower f one one)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hD : Γ ⊢[PRAAx] le one D)
    (nodes : Γ ⊢[PRAAx] allNodes J S X U A K rb κ f Ru Rt Pw d D) :
    let h := chartAgreeH J (A*S) (A*U) K rb κ f (chartOrigin J) Ru Rt Pw
    let v := chartAgreeV J (A*S) (A*U) K rb κ f (chartOrigin J) Ru Rt Pw
    let W := rowCount (A*S) (A*X)
    let H := two*(A*U)
    Γ ⊢[PRAAx] h (A*X) zero W one D ⋏ h (A*X) (zero+H) W one D ⋏
      v zero (A*X+W) H one D ⋏ v zero (A*X) H one D := by
  dsimp only
  have edge := left_le_right A S X (by ipra_le! with [hX] : Γ ⊢[PRAAx] le X (two*S))
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  all_goals
    ipra_enter [hi] with [hS,hA,pos,hX,left,right,hU,miss,hf,fl,hP,hD,nodes,edge]
    refine at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hA pos hX left right hU miss hf fl hP hD nodes ?_
  · exact bottom_on _ _ _ _ _ hi
  · exact top_on _ _ _ _ _ hi
  · exact right_on _ _ _ _ _ edge hi
  · exact left_on _ _ _ _ _ edge hi

#print axioms at_mesh
#print axioms at_node
#print axioms sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWeightedNodes
