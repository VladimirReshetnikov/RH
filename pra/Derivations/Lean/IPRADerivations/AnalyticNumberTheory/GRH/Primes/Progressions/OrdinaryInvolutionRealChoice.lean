import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPolyCap

/-! Choose the unweighted cap first, the final real precision next
and the kernel clock last. The optional increments allow extra mesh
and observation precision without changing the chosen contour. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRealChoice

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryChoice (choice floor floor_eq threshold)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RationalGaussianEmbedding (axis)
open RHContourMellinSlacks (slacks)
open RHContourQueryWeights (radius)
open RHContourRealShares (shares)
open RHContourRowBound (size big)

open GaussianRationalMetric (bounded)

def priorCost (N y U V : PTm 1) :=
  let w := (OrdinaryInvolutionQueryChoice.frame N y zero zero).initial
  RHContourPolyCap.cap w.J w.H w.rb w.f w.r0 U V

private theorem regular_at {Γ : List (Fm PTm 1)} (w : RHContourWindow.Window 1) (U V B : PTm 1)
    (hK : Γ ⊢[PRAAx] bounded w.K U one) (hκ : Γ ⊢[PRAAx] bounded w.κ V one)
    (room : Γ ⊢[PRAAx] le (RHContourPolyCap.cap w.J w.H w.rb w.f w.r0 U V) B) :
    Γ ⊢[PRAAx] RHContourShiftContinuation.regular w (OrdinaryInvolutionMellinTable.limit w B) := by
  have step : Γ ⊢[PRAAx] le B (OrdinaryInvolutionMellinTable.limit w B) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left B
      (RHContourWindowWeight.cost_positive w.J w.H w.f w.r0))
  exact AgreementChainModel.disk_cap_mono _ _ _ _ _ _ _ (le_refl _) (le_refl _)
    (mul_le_mul_right _ (le_trans room step)) (RHContourPolyCap.bound w.J w.H
      w.K w.rb w.κ w.f w.r0 U V hK hκ)

private theorem prior_eq (r : Request) (U V : PTm 1) :
    let w := r.rule.window r.N r.y
    priorCost r.N r.y U V = RHContourPolyCap.cap w.J w.H w.rb w.f w.r0 U V := by
  simp only [priorCost,OrdinaryInvolutionQueryChoice.frame,Request.initial,Request.frame,
    Request.rule,OrdinaryInvolutionMellinEndpoint.Rule.window,OrdinaryInvolutionMellinEndpoint.Rule.plan,
    OrdinaryInvolutionSchedule.Plan.model,OrdinaryInvolutionSchedule.Plan.frame,
    OrdinaryInvolutionSchedule.Plan.chart,OrdinaryInvolutionSchedule.Plan.J,
    OrdinaryInvolutionSchedule.Plan.width,OrdinaryInvolutionFixedScale.window,
    OrdinaryInvolutionCompactEndpoint.window,OrdinaryInvolutionTubeEndpoint.model,
    RHContourTubeContradiction.window,RHContourWindow.Window.rb,RHContourWindow.Window.r0]

theorem regular_of_bounds {Γ : List (Fm PTm 1)} (r : Request) (U V : PTm 1)
    (hK : Γ ⊢[PRAAx] bounded r.K U one) (hκ : Γ ⊢[PRAAx] bounded r.κ V one)
    (room : Γ ⊢[PRAAx] le (priorCost r.N r.y U V) r.B) :
    Γ ⊢[PRAAx] r.rule.regular r.N r.y := by
  rw [prior_eq r U V] at room
  exact regular_at (r.rule.window r.N r.y) U V r.B hK hκ room

structure Parameters where
  K : PTm 1
  κ : PTm 1
  W : PTm 1
  D : PTm 1
  c : PTm 1
  A : PTm 1
  meshExtra : PTm 1
  finalExtra : PTm 1
  kernelExtra : PTm 1

namespace Parameters

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)

def polyCost := priorCost N y (size s.K) (size s.κ)

def B := floor N y s.K s.κ + (two*(one+s.A)+one+s.polyCost N y)
def base := choice N y s.K s.κ (s.B N y) s.meshExtra zero

def P :=
  let r := s.base N y
  r.l + r.finalFloor s.W s.D s.c + s.finalExtra

def p :=
  let r := s.base N y
  threshold N y s.K s.κ (s.B N y) + r.accuracy +
    r.kernelFloor s.W s.D s.c (s.P N y) + s.kernelExtra

def request := choice N y s.K s.κ (s.B N y) s.meshExtra (s.p N y)

theorem barrier :
    Γ ⊢[PRAAx] le (threshold N y s.K s.κ (s.B N y)) (s.p N y) :=
  le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))

theorem budget :
    let r := s.request N y
    let P := s.P N y
    Γ ⊢[PRAAx] le r.floor r.B ⋏ le (two*(one+s.A)+one) r.B ⋏
      le r.l P ⋏ le r.accuracy r.p ⋏ le (r.finalFloor s.W s.D s.c) P ⋏
      le (r.kernelFloor s.W s.D s.c P) r.p := by
  intro r P
  have hc : r.floor = floor N y s.K s.κ := floor_eq _ _ _ _ _ _ _
  rw [hc]
  ipra_split!
  · exact le_add_right _ _
  · exact le_trans (le_add_right _ _) (le_add_left _ _)
  · exact le_trans (le_add_right _ _) (le_add_right _ _)
  · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_trans (le_add_left _ _) (le_add_right _ _)

theorem regular :
    Γ ⊢[PRAAx] (s.request N y).rule.regular N y :=
  regular_of_bounds (s.request N y) (size s.K) (size s.κ) (big _) (big _)
    (le_trans (le_add_left _ _) (le_add_left _ _))

def test (g : Grid) (G : PTm 3) :=
  (s.request N y).diskTest s.W s.D s.c (s.P N y) g G s.A

theorem cover (g : Grid) (G : PTm 3) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hK : Γ ⊢[PRAAx] axis s.K) (hκ : Γ ⊢[PRAAx] axis s.κ)
    (hw : Γ ⊢[PRAAx] le one s.W) (hd : Γ ⊢[PRAAx] le one s.D) :
    let r := s.request N y
    (Γ ⊢[PRAAx] slacks r.grid (shares g) r.count Request.x r.p r.w.C r.w.E r.K r.κ r.w.f
      (radius r.K r.κ r.l) r.payload) →
    (Γ ⊢[PRAAx] s.test N y g G) →
    (Γ ⊢[PRAAx] r.rule.covers N y) := by
  intro r rows tests
  ipra_rcases s.budget (Γ := Γ) N y as ⟨hc,cap,hl,hp,hP,hk⟩
  exact r.scheduled s.W s.D s.c (s.P N y) g G s.A hN hK hκ hc (le_refl _)
    cap hw hd hl hp hP hk rows tests

end Parameters

#print axioms Parameters.barrier
#print axioms Parameters.budget
#print axioms Parameters.regular
#print axioms Parameters.cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRealChoice
