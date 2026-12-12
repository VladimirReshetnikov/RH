import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionContourEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWeightedNodes

/-! Ordinary RH from a selected prime and a pointwise approximation to
the reference transform at both cutoffs. The weight is the actual number
of columns, and the pole lies strictly between one half and the left edge.
No geometric or mesh payments remain among the analytic hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionWindowEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourJoinPoleTest (joint_mesh_positive)
open FarRightLinks (natural_inverse natural_lower)
open GaussianRationalL1 (raw_den_positive)
open GeneratedExponentTables (count)
open OrdinaryInvolutionContourEndpoint (lengthFloor small SelectedInputs rh_of_selected_and_contours)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart baseS baseX geometry chart chart_length)
open RHContourListsMarks (fine mark_left_ge)
open RHContourTowerContext (context)
open RHContourChartPoles (exterior)
open RHContourWindow (Window)
open RHContourWeightedNodes (uniform at_mesh sides)
open RHEndpointUnit (cutoff unitContext)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- β = 1/2 + 1/(16 L), using the report length L. -/
def window (c : Chart n) (K κ Pw d : PTm n) : Window n :=
  ⟨c.J,c.S,c.X,c.U,c.J+num 5,c.Ru,c.Rt,K,num 8*c.r.L+one,num 16*c.r.L,
    κ,naturalPoint (succ (count modulus)),Pw,d⟩

/-- Common geometry for the weighted and unweighted formulations.
In particular the left edge is between 1/2 and 3/4 on every mesh. -/
theorem window_geometry (c : Chart n) (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] le one c.S ⋏ le one c.X ⋏ lt c.X c.S ⋏ le c.S c.U ⋏
      le c.U (c.S*(c.J+num 5)) ⋏ le one (num 16*c.r.L) ⋏
      lt (c.S*(num 8*c.r.L+one)) (c.X*(num 16*c.r.L)) ⋏
      le c.S (two*c.X) ⋏ le (num 4*c.X) (num 3*c.S) := by
  ipra_rcases geometry c.J c.T c.R hT as ⟨hS,ltX,low,high,outside,inside⟩
  have base : Γ ⊢[PRAAx] le one (baseX c.T) := by ipra_pos using [baseX]
  have mark := mark_left_ge c.J (baseS c.T) (baseX c.T) c.R base
  have pos : Γ ⊢[PRAAx] le one c.X := by
    ipra_le! with [mark,mul_le_mul_right (fine c.R) base] using [Chart.X,fine]
  have hL : Γ ⊢[PRAAx] le one c.r.L :=
    c.report_positive hT
  have edge : Γ ⊢[PRAAx] le ((num 8*c.r.L+one)*c.S) ((num 16*c.r.L)*c.X) := c.report_cover _ _ inside
  have hs : Γ ⊢[PRAAx] le one c.S := hS
  have strict : Γ ⊢[PRAAx] lt (c.S*(num 8*c.r.L+one)) (c.X*(num 16*c.r.L)) := by
    change Γ ⊢[PRAAx] lt (c.S*(num 8*(two*(two*(two*c.T)))+one)) (c.X*(num 16*(two*(two*(two*c.T)))))
    change Γ ⊢[PRAAx] le ((num 8*(two*(two*c.T))+one)*c.S) ((num 16*(two*(two*c.T)))*c.X) at inside
    ipra_le! with [inside,hs]
  have height : Γ ⊢[PRAAx] le c.S c.U := le_trans (by ipra_le! using [Chart.S]) low
  have left : Γ ⊢[PRAAx] le c.S (two*c.X) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 8*c.r.L) by ipra_pos with [hL])
    ipra_le! with [edge]
  have outer : Γ ⊢[PRAAx] le ((num 16*(two*c.T))*c.X) ((num 8*(two*c.T)+one)*c.S) := outside
  have right : Γ ⊢[PRAAx] le (num 4*c.X) (num 3*c.S) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 8*c.T) by ipra_pos with [hT])
    ipra_le! with [outer,mul_le_mul_right c.S hT]
  exact .andI hS (.andI pos (.andI ltX (.andI height (.andI high (.andI
    (by ipra_pos with [hL]) (.andI strict (.andI left right)))))))

theorem upper (c : Chart n) (K κ Pw d extra : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (near : Γ ⊢[PRAAx] (window c K κ Pw d).agreement extra) :
    Γ ⊢[PRAAx] small c ((window c K κ Pw d).F extra) := by
  ipra_rcases window_geometry c hT as ⟨hS,pos,ltX,low,high,hE,strict,_,_⟩
  exact (window c K κ Pw d).upper extra hS pos ltX (le_trans hS low) high hE strict hP
    (natural_inverse _) near

/-- A weighted estimate on all refinements. This formula does not
mention the computed integration mesh. -/
def weighted (w : Window n) :=
  uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D

/-- Pass from the continuation estimate to the four sampled sides.
Only here is the mesh specialized to the one computed from the table. -/
theorem agreement_of_weighted (c : Chart n) (K κ Pw d extra : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (approx : Γ ⊢[PRAAx] weighted (window c K κ Pw d)) :
    Γ ⊢[PRAAx] (window c K κ Pw d).agreement extra := by
  let w := window c K κ Pw d
  ipra_rcases window_geometry c hT as ⟨hS,pos,ltX,low,_,hE,strict,left,right⟩
  have hG : Γ ⊢[PRAAx] le one (w.G extra) := by ipra_pos using [Window.G]
  have hA : Γ ⊢[PRAAx] le one (w.A extra) :=
    joint_mesh_positive _ _ _ (Common.one_le_mul _ _ hG (raw_den_positive _))
  have nodes := at_mesh w.J w.S w.X w.U (w.A extra) w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D
    approx hA
  exact sides w.J w.S w.X w.U (w.A extra) w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D
    hS hA pos ltX left right low (exterior _ _ _ _ _ _ hE strict) (natural_inverse _)
    (natural_lower _) hP (le_add_right _ _) nodes

/-- Principal length and split remain flexible. Mesh refinement
is computed from the lists and the window, with optional extra steps. -/
structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  K : PTm 2
  κ : PTm 2
  Pw : PTm 2
  d : PTm 2
  extra : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ d
  near : context unitContext cutoff y L ⊢[PRAAx] (window (chart cutoff y L k) K κ Pw d).agreement extra

def Inputs.toSelectedInputs {y : PTm 1} (a : Inputs y) : SelectedInputs y :=
  let c := chart cutoff y a.L a.k
  let w := window c a.K a.κ a.Pw a.d
  ⟨⟨a.L,a.k,w.F a.extra,a.lengthPaid,a.late,w.mesh a.extra⟩,a.selected,
    upper c a.K a.κ a.Pw a.d a.extra (chart_length _ _ _ a.k (le_add_left _ _)) a.table a.near⟩

/-- This implication still needs the actual prime selection and the
polynomial approximation at the four sides for each cutoff. -/
theorem rh_of_selected_and_windows (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_contours a.toSelectedInputs b.toSelectedInputs

/-- Inputs before specializing the integration mesh. -/
structure WeightedInputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  K : PTm 2
  κ : PTm 2
  Pw : PTm 2
  d : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ d
  approx : context unitContext cutoff y L ⊢[PRAAx] weighted (window (chart cutoff y L k) K κ Pw d)

def WeightedInputs.toInputs {y : PTm 1} (a : WeightedInputs y) : Inputs y :=
  ⟨a.L,a.k,a.K,a.κ,a.Pw,a.d,zero,a.lengthPaid,a.late,a.selected,a.table,
    agreement_of_weighted (chart cutoff y a.L a.k) a.K a.κ a.Pw a.d zero
      (chart_length _ _ _ a.k (le_add_left _ _)) a.table a.approx⟩

theorem rh_of_selected_and_weighted_nodes
    (a : WeightedInputs cutoff) (b : WeightedInputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_windows a.toInputs b.toInputs

#print axioms window_geometry
#print axioms agreement_of_weighted
#print axioms rh_of_selected_and_weighted_nodes
#print axioms upper
#print axioms rh_of_selected_and_windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionWindowEndpoint
