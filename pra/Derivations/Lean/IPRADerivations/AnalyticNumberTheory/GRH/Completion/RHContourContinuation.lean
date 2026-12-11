import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindow

/-! Continue one local estimate to the whole contour. The degree
must pay the initial precision, and the window must be bounded on
small disks along the path. No target mesh enters these conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourContinuation

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (centreApart)
open ContourCountRoots (offSides)
open ContourJoinNodeClear (onContour)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalL1 (initial_bounded)
open GaussianRationalMetric (bounded)
open RationalArgmin (denominator_positive)
open RetainedRectangleRootSelection (crossingBit)
open RHContourControl (diskBound caps of_caps)
open RHContourSeed (seed start)
open RHContourSegment (steps)
open RHContourSweep (startBits)
open RHContourSweepDegree (enough pay demand_grows all_costs)
open RHContourSweepExit (bits target all_points)
open RHContourThreeSides (base base_at)
open RHContourUniformApart (scale centre positive)
open RHContourWeightedNodes (uniform)
open RHContourWindow (Window)
open WeightedContourNode (residue windowTable window_table_length)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem apart_congr {c z rb Ru Rt F : PTm n}
    (eq : Γ ⊢[PRAAx] c ≐ z) (h : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt z one F := by
  ipra_transport h with [eq]

theorem base_apart (J S X U Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S))
    (offU : Γ ⊢[PRAAx] offSides J S X U Ru) (offT : Γ ⊢[PRAAx] offSides J S X U Rt)
    (miss : Γ ⊢[PRAAx] crossingBit J S X U rb ≐ zero) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (base J) one (scale J S U Ru Rt rb) := by
  have on : Γ ⊢[PRAAx] onContour one S X U (two*(one*S)) (one*U) :=
    .andI (.andI (by ipra_le! with [hX]) (.andI (le_refl _) (by ipra_le!)))
      (.orI₁ (.orI₂ (.eqRefl _)))
  exact apart_congr (base_at J one S U (le_refl _) hS).eqSymm
    (centre J S X U _ _ _ Ru Rt rb hS (le_refl _) offU offT miss on)

variable (w : Window n)

def P := windowTable w.Pw w.d w.f w.r0
def N := w.d+(one+one)
def F := scale w.J w.S w.U w.Ru w.Rt w.rb
def L := diskBound w.J w.H (polyTable w.K w.rb w.κ w.f w.r0)
def T := steps w.J w.H (F w)
def last (B : PTm n) := target w.Ru w.Rt (F w) w.Bc (L w) B (N w) w.D
def first (B : PTm n) :=
  startBits w.Ru w.Rt (F w) w.Bc (L w) B (N w) (T w) (last w B)

def estimates (B : PTm n) :=
  caps w.J w.S w.X w.U (P w) (F w) B ⋏
  enough w.Ru w.Rt (F w) w.Bc (N w) (first w B) ⋏
  seed (P w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt (base w.J) (F w) (first w B)

theorem residue_bound :
    Γ ⊢[PRAAx] bounded (residue w.K w.rb w.f w.r0) w.Bc one := by
  have hd : Γ ⊢[PRAAx] le one w.Dc := denominator_positive _
  exact bounded_radius_mono _ w.Bc w.Dc w.Bc one hd (le_refl _)
    (mul_le_mul_left _ hd) (initial_bounded _)

theorem uniform_of_estimates (B : PTm n)
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (offU : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Ru)
    (offT : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Rt)
    (miss : Γ ⊢[PRAAx] crossingBit w.J w.S w.X w.U w.rb ≐ zero)
    (given : Γ ⊢[PRAAx] estimates w B) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D := by
  unfold estimates at given
  ipra_rcases given as ⟨cap,degree,approx⟩
  have hF := positive w.J w.S w.U w.Ru w.Rt w.rb hS
  have hN : Γ ⊢[PRAAx] le one (N w) := by ipra_pos using [N]
  have hP := window_table_length (Γ := Γ) w.Pw w.d w.f w.r0
  have res := residue_bound (Γ := Γ) w
  have controls := of_caps w.J w.S w.X w.U w.H (P w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt B
    hS hX high offU offT miss cap
  have far := base_apart _ _ _ _ _ _ _ hS hX offU offT miss
  have obs := start _ _ _ _ _ _ _ _ _ _ _ _ _ hF hN hP far res degree approx
  ipra_rcases all_costs w.Ru w.Rt (F w) w.Bc (L w) B (N w) (T w) (last w B) degree as ⟨costs,hp⟩
  have paid := pay _ _ _ _ _ _ (bits w.D) degree (le_trans (demand_grows _ _ _) hp)
  exact all_points w.J w.S w.X w.U w.H w.Pw w.d w.K w.rb w.κ w.f w.Ru w.Rt (F w) w.Bc (L w) B w.D
    (.andI (le_add_right _ _) (.andI paid (.andI hS (.andI hX (.andI hU (.andI high
      (.andI hF (.andI hN (.andI hP (.andI res (.andI controls (.andI costs obs))))))))))))

#print axioms base_apart
#print axioms residue_bound
#print axioms uniform_of_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourContinuation
