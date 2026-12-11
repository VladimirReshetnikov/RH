import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionContourEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks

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
open FarRightLinks (natural_inverse)
open GeneratedExponentTables (count)
open OrdinaryInvolutionContourEndpoint (lengthFloor small SelectedInputs rh_of_selected_and_contours)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart baseS baseX geometry chart chart_length)
open RHContourListsMarks (fine mark_left_ge)
open RHContourTowerContext (context)
open RHContourWindow (Window)
open RHEndpointUnit (cutoff unitContext)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- β = 1/2 + 1/(32 L), using the report length L. -/
def window (c : Chart n) (K κ Pw d : PTm n) : Window n :=
  ⟨c.J,c.S,c.X,c.U,c.J+num 5,c.Ru,c.Rt,K,num 8*(two*c.r.L)+one,num 16*(two*c.r.L),
    κ,naturalPoint (succ (count modulus)),Pw,d⟩

theorem upper (c : Chart n) (K κ Pw d extra : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (near : Γ ⊢[PRAAx] (window c K κ Pw d).agreement extra) :
    Γ ⊢[PRAAx] small c ((window c K κ Pw d).F extra) := by
  ipra_rcases geometry c.J c.T c.R hT as ⟨hS,ltX,low,high,_,inside⟩
  have base : Γ ⊢[PRAAx] le one (baseX c.T) := by ipra_pos using [baseX]
  have mark := mark_left_ge c.J (baseS c.T) (baseX c.T) c.R base
  have pos : Γ ⊢[PRAAx] le one c.X := by
    ipra_le! with [mark,mul_le_mul_right (fine c.R) base] using [Chart.X,fine]
  have height : Γ ⊢[PRAAx] le one c.U :=
    le_trans (Common.one_le_mul _ _ hS (by ipra_pos)) low
  have hL : Γ ⊢[PRAAx] le one c.r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have edge : Γ ⊢[PRAAx] le ((num 8*c.r.L+one)*c.S) ((num 16*c.r.L)*c.X) := inside
  have hs : Γ ⊢[PRAAx] le one c.S := hS
  have strict : Γ ⊢[PRAAx] lt (c.S*(num 8*(two*c.r.L)+one)) (c.X*(num 16*(two*c.r.L))) := by
    ipra_le! with [edge,hs]
  exact (window c K κ Pw d).upper extra hS pos ltX height high
    (by change Γ ⊢[PRAAx] le one (num 16*(two*c.r.L)); ipra_pos with [hL]) strict hP
    (natural_inverse _) near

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

#print axioms upper
#print axioms rh_of_selected_and_windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionWindowEndpoint
