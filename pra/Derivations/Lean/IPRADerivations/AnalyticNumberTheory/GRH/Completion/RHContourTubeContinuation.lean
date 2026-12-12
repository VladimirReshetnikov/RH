import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourContinuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeparation

/-! Continuation with scale S independent of raw root denominators.
If both lists and the reference pole avoid the tubes, only the
logarithms of the list lengths enter the required starting accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeContinuation

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (centreApart)
open ContourJoinNodeClear (onContour)
open RetainedHorizontalContourGeometry (centered)
open RHContourChartStep (rows)
open RHContourContinuation (P N L residue_bound)
open RHContourControl (diskBound caps meshCap columnCap local_bound_of_cap)
open FinitePolePilotChain (diskCap subst_diskCap)
open RHContourWindowCosts (radius disk_cap)
open RHContourSeed (seed start)
open RHContourSegment (steps)
open RHContourSegmentPath (controls mesh)
open RHContourSweep (startBits)
open RHContourSweepDegree (pay demand_grows all_costs)
open RHContourSweepExit (bits target all_points)
open RHContourSweepOrder (order pays)
open RHContourThreeSides (base base_at)
open RHContourTube (guarded outside exterior_distance)
open RHContourSeparation (separated of_guarded at_node)
open RHContourWeightedNodes (uniform)
open RHContourWindow (Window)
open WeightedContourNode (window_table_length)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem centre_of_separated (J S X U A x j Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (gu : Γ ⊢[PRAAx] separated J S X U Ru) (gt : Γ ⊢[PRAAx] separated J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb)
    (atEdge : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (centered J x (A*S) j (A*U)) one S :=
  .andI (at_node _ _ _ _ _ _ _ _ gu hA atEdge)
    (.andI (at_node _ _ _ _ _ _ _ _ gt hA atEdge)
      (exterior_distance _ _ _ _ _ _ _ _ hS hA gap atEdge))

theorem centre (J S X U A x j Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (gu : Γ ⊢[PRAAx] guarded J S X U Ru) (gt : Γ ⊢[PRAAx] guarded J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb)
    (atEdge : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (centered J x (A*S) j (A*U)) one S :=
  centre_of_separated J S X U A x j Ru Rt rb hS hA
    (of_guarded _ _ _ _ _ hS gu) (of_guarded _ _ _ _ _ hS gt) gap atEdge

private theorem apart_congr {c z rb Ru Rt S : PTm n}
    (eq : Γ ⊢[PRAAx] c ≐ z) (h : Γ ⊢[PRAAx] centreApart rb Ru Rt c one S) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt z one S := by
  ipra_transport h with [eq]

theorem base_of_separated (J S X U Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S))
    (gu : Γ ⊢[PRAAx] separated J S X U Ru) (gt : Γ ⊢[PRAAx] separated J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (base J) one S := by
  have atEdge : Γ ⊢[PRAAx] onContour one S X U (two*(one*S)) (one*U) :=
    .andI (.andI (by ipra_le! with [hX]) (.andI (le_refl _) (by ipra_le!)))
      (.orI₁ (.orI₂ (.eqRefl _)))
  exact apart_congr (base_at J one S U (le_refl _) hS).eqSymm
    (centre_of_separated J S X U _ _ _ Ru Rt rb hS (le_refl _) gu gt gap atEdge)

theorem at_base (J S X U Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S))
    (gu : Γ ⊢[PRAAx] guarded J S X U Ru) (gt : Γ ⊢[PRAAx] guarded J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (base J) one S :=
  base_of_separated J S X U Ru Rt rb hS hX
    (of_guarded _ _ _ _ _ hS gu) (of_guarded _ _ _ _ _ hS gt) gap

/-- A single disk covers both the regular part on the contour and
the disk at the displaced starting point. -/
def regularCap (J H K rb κ f r0 A : PTm n) :=
  diskCap (polyTable K rb κ f r0) (two*radius J H+one) one A one

ipra_subst regularCap [subst_diskCap,WeightedContourTables.subst_polyTable,radius]

theorem regular_auto (J H K rb κ f r0 : PTm n) :
    Γ ⊢[PRAAx] regularCap J H K rb κ f r0 (diskBound J H (polyTable K rb κ f r0)) :=
  disk_cap _ _ (le_add_left _ _)

theorem control_of_cap (J S X U H P K rb κ f r0 Ru Rt A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (gu : Γ ⊢[PRAAx] separated J S X U Ru) (gt : Γ ⊢[PRAAx] separated J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb)
    (poly : Γ ⊢[PRAAx] regularCap J H K rb κ f r0 A)
    (upper : Γ ⊢[PRAAx] caps J S X U P S B) :
    Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt S A B := by
  unfold controls
  ipra_enter [hA] with [hS,hX,hU,gu,gt,gap,upper,poly] using [subst_regularCap]
  ipra_specialize upper at (var 0) as cols with [hA] using [caps]
  unfold mesh
  ipra_enter [atEdge] with [hA,hS,hX,hU,gu,gt,gap,cols,poly] using [subst_regularCap]
  ipra_specialize cols at (var 1) as col using [meshCap]
  ipra_specialize col at (var 0) as win with [atEdge] using [columnCap]
  exact .andI (centre_of_separated _ _ _ _ _ _ _ _ _ _ hS hA gu gt gap atEdge)
    (.andI (local_bound_of_cap _ _ _ _ _ _ _ _ _ _ _ hS hA hX hU hS atEdge poly) win)

theorem control (J S X U H P K rb κ f r0 Ru Rt B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (gu : Γ ⊢[PRAAx] separated J S X U Ru) (gt : Γ ⊢[PRAAx] separated J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb)
    (upper : Γ ⊢[PRAAx] caps J S X U P S B) :
    Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt S (diskBound J H (polyTable K rb κ f r0)) B :=
  control_of_cap J S X U H P K rb κ f r0 Ru Rt _ B hS hX hU gu gt gap
    (regular_auto _ _ _ _ _ _ _) upper

theorem of_caps (J S X U H P K rb κ f r0 Ru Rt B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (gu : Γ ⊢[PRAAx] guarded J S X U Ru) (gt : Γ ⊢[PRAAx] guarded J S X U Rt)
    (gap : Γ ⊢[PRAAx] outside J S X U rb)
    (upper : Γ ⊢[PRAAx] caps J S X U P S B) :
    Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt S (diskBound J H (polyTable K rb κ f r0)) B :=
  control J S X U H P K rb κ f r0 Ru Rt B hS hX hU
    (of_guarded _ _ _ _ _ hS gu) (of_guarded _ _ _ _ _ hS gt) gap upper

variable (w : Window n) (B : PTm n)

def T := steps w.J w.H w.S
def degree := order w.Ru w.Rt w.S w.Bc (L w) B (T w) w.D
def sized : Window n := {w with d := degree w B}
def last := target w.Ru w.Rt w.S w.Bc (L w) B (N (sized w B)) w.D
def first := startBits w.Ru w.Rt w.S w.Bc (L w) B (N (sized w B)) (T w) (last w B)

def estimates :=
  let table := P (sized w B)
  caps w.J w.S w.X w.U table w.S B ⋏
  seed table w.K w.rb w.κ w.f w.r0 w.Ru w.Rt (base w.J) w.S (first w B)

/-- After the starting rows have been verified at the prescribed
degree, use the original three-side route at every refinement. -/
theorem nodes_of_started_at (A : PTm n)
    (poly : Γ ⊢[PRAAx] regularCap w.J w.H w.K w.rb w.κ w.f w.r0 A)
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (gu : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (upper : Γ ⊢[PRAAx] caps w.J w.S w.X w.U (P w) w.S B)
    (degreeRoom : Γ ⊢[PRAAx]
      RHContourSweepDegree.enough w.Ru w.Rt w.S w.Bc (N w)
        (startBits w.Ru w.Rt w.S w.Bc A B (N w) (T w)
          (target w.Ru w.Rt w.S w.Bc A B (N w) w.D)))
    (obs : Γ ⊢[PRAAx] rows (P w) (N w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt
      (base w.J) (RHContourSegment.scale w.S)
      (startBits w.Ru w.Rt w.S w.Bc A B (N w) (T w)
        (target w.Ru w.Rt w.S w.Bc A B (N w) w.D))) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D := by
  let p := target w.Ru w.Rt w.S w.Bc A B (N w) w.D
  have hN : Γ ⊢[PRAAx] le one (N w) := by ipra_pos using [N]
  have hP := window_table_length (Γ := Γ) w.Pw w.d w.f w.r0
  have res := residue_bound (Γ := Γ) w
  have control := control_of_cap w.J w.S w.X w.U w.H (P w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt A B
    hS hX high gu gt gap poly upper
  ipra_rcases all_costs w.Ru w.Rt w.S w.Bc A B (N w) (T w) p degreeRoom as ⟨costs,hp⟩
  have paid := pay _ _ _ _ _ _ (bits w.D) degreeRoom (le_trans (demand_grows _ _ _) hp)
  exact all_points w.J w.S w.X w.U w.H w.Pw w.d w.K w.rb w.κ w.f w.Ru w.Rt w.S w.Bc A B w.D
    (.andI (le_add_right _ _) (.andI paid (.andI hS (.andI hX (.andI hU (.andI high
      (.andI hS (.andI hN (.andI hP (.andI res (.andI control (.andI costs obs))))))))))))

theorem nodes_of_started
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (gu : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (upper : Γ ⊢[PRAAx] caps w.J w.S w.X w.U (P w) w.S B)
    (degreeRoom : Γ ⊢[PRAAx]
      RHContourSweepDegree.enough w.Ru w.Rt w.S w.Bc (N w)
        (startBits w.Ru w.Rt w.S w.Bc (L w) B (N w) (T w)
          (target w.Ru w.Rt w.S w.Bc (L w) B (N w) w.D)))
    (obs : Γ ⊢[PRAAx] rows (P w) (N w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt
      (base w.J) (RHContourSegment.scale w.S)
      (startBits w.Ru w.Rt w.S w.Bc (L w) B (N w) (T w)
        (target w.Ru w.Rt w.S w.Bc (L w) B (N w) w.D))) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D :=
  nodes_of_started_at w B (L w) (regular_auto _ _ _ _ _ _ _) hS hX hU high gu gt gap
    upper degreeRoom obs

theorem nodes_of_separated
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (gu : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (given : Γ ⊢[PRAAx] estimates w B) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw (degree w B) w.D := by
  let d := degree w B
  let n := N (sized w B)
  have hN : Γ ⊢[PRAAx] le one n := by ipra_pos using [n,N]
  have hP := window_table_length (Γ := Γ) w.Pw d w.f w.r0
  have res := residue_bound (Γ := Γ) w
  have far := base_of_separated _ _ _ _ _ _ _ hS hX gu gt gap
  have enough := pays (Γ := Γ) w.Ru w.Rt w.S w.Bc (L w) B (T w) w.D
  have obs := start _ _ _ _ _ _ _ _ _ _ _ _ _ hS hN hP far res enough given.andE₂
  exact nodes_of_started (sized w B) B hS hX hU high gu gt gap given.andE₁ enough obs

theorem nodes
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (gu : Γ ⊢[PRAAx] guarded w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] guarded w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (given : Γ ⊢[PRAAx] estimates w B) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw (degree w B) w.D :=
  nodes_of_separated w B hS hX hU high
    (of_guarded _ _ _ _ _ hS gu) (of_guarded _ _ _ _ _ hS gt) gap given

#print axioms centre
#print axioms of_caps
#print axioms nodes_of_started_at
#print axioms nodes_of_started
#print axioms nodes_of_separated
#print axioms nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeContinuation
