import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeContinuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowWeight

/-! Start the tube continuation on the displaced right disk and use
the same contour, mesh and root lists after the first chart step. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftContinuation

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (centreApart modelRadius)
open ChartDictionaryAffine (centreCap)
open GaussianRootSchedule (binaryLength)
open RHContourContinuation (P N L residue_bound)
open RHContourControl (caps)
open RHContourSeed (seed)
open RHContourSeparation (separated)
open RHContourShiftClearance (right_clearance)
open RHContourShiftedSeed (rightCentre seedClock start_from_right)
open RHContourSweep (startBits)
open RHContourSweepDegree (demand_grows enough)
open RHContourSweepExit (target)
open RHContourThreeSides (base)
open RHContourTube (outside)
open RHContourTubeContinuation (T base_of_separated nodes_of_started)
open RHContourWeightedNodes (uniform)
open RHContourWindow (Window)
open RHContourWindowWeight (right_disk)
open WeightedContourNode (window_table_length)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (w : Window n) (B : PTm n)

def degree := RHContourShiftOrder.order w.Ru w.Rt w.S w.Bc (L w) B (T w) w.D
def sized : Window n := {w with d := degree w B}
def last := target w.Ru w.Rt w.S w.Bc (L w) B (N (sized w B)) w.D
def first := startBits w.Ru w.Rt w.S w.Bc (L w) B (N (sized w B)) (T w) (last w B)
def seedPrecision := seedClock w.Ru w.Rt w.S w.Bc (L w) B (N (sized w B)) (first w B)

def estimates :=
  let table := P (sized w B)
  let right := rightCentre w.J w.S
  caps w.J w.S w.X w.U table w.S B ⋏ centreApart w.rb w.Ru w.Rt (base w.J) two w.S ⋏
    centreCap table right one (two*w.S) B one ⋏
    seed table w.K w.rb w.κ w.f w.r0 w.Ru w.Rt right w.S (seedPrecision w B)

theorem nodes_of_separated
    (hS : Γ ⊢[PRAAx] le one w.S) (hX : Γ ⊢[PRAAx] le w.X (two*w.S))
    (hU : Γ ⊢[PRAAx] le one w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (gu : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (given : Γ ⊢[PRAAx] estimates w B) :
    Γ ⊢[PRAAx] uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw (degree w B) w.D := by
  let d := degree w B
  let v := sized w B
  let n := N v
  have hN : Γ ⊢[PRAAx] le one n := by ipra_pos using [n,N]
  have hP := window_table_length (Γ := Γ) w.Pw d w.f w.r0
  have baseClear := base_of_separated _ _ _ _ _ _ _ hS hX gu gt gap
  have res := residue_bound (Γ := Γ) w
  have enoughShift : Γ ⊢[PRAAx] enough w.Ru w.Rt w.S w.Bc n (seedPrecision w B) :=
    RHContourShiftOrder.pays w.Ru w.Rt w.S w.Bc (L w) B (T w) w.D
  have more : Γ ⊢[PRAAx] le (first w B) (seedPrecision w B) := demand_grows _ _ _
  have enoughBase : Γ ⊢[PRAAx] enough w.Ru w.Rt w.S w.Bc n (first w B) :=
    le_trans (add_le_add_left (binaryLength (modelRadius w.Ru w.Rt w.S w.Bc)) (add_le_add_right two more))
      enoughShift
  unfold estimates at given
  ipra_rcases given as ⟨upper, extra, cap, approx⟩
  have rightClear := right_clearance w.J w.S w.rb w.Ru w.Rt hS extra
  have poly := right_disk w.J w.H w.S (polyTable w.K w.rb w.κ w.f w.r0) hS
  have obs := start_from_right (P v) n w.K w.rb w.κ w.f w.r0 w.Ru w.Rt w.J w.S w.Bc (L w) B (first w B)
    hS hN hP rightClear baseClear res poly cap enoughShift approx
  exact nodes_of_started v B hS hX hU high gu gt gap upper enoughBase obs

#print axioms nodes_of_separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftContinuation
