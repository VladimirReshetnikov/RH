import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionVertexEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuerySample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! Choose one common split stage, one vertex mesh and one Mellin grid.
The lower bound on the real envelope uses only the initial frame. The
reserve for explicit quadrature and the kernel clock may be raised
after fixing the stages and the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionFixedScale (window)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionMellinEndpoint (Rule)
open OrdinaryInvolutionSchedule (Plan)
open PrimeRemainderDyadicLaplaceQuadrature (nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourEnvelope (size)
open RHContourMellinGrid (ready)
open RHContourMellinSample (demand)
open RHContourMellinTablePayment (comparisonBits)
open RHContourQuery (base fixed)
open RHContourQueryPrecision (digits slope)
open RHContourQueryStages (reserve guards)
open RHContourShiftContinuation (degree)
open RHContourShortCosts (weight)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff)
open RHContourWindowWeight (cost cost_positive)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

/-- The unweighted envelope is bounded by B, the row numerator by
C times the square of the cutoff, the model and explicit errors by
A and T in units of the chosen accuracy. -/
structure Request where
  N : PTm 1
  y : PTm 1
  K : PTm 1
  κ : PTm 1
  B : PTm 1
  C : PTm 1
  A : PTm 1
  T : PTm 1
  extra : PTm 1
  p : PTm 1

private theorem at_base (q d b r e : PTm 1) (w : RHContourWindow.Window 1) (B C A W : PTm 1)
    (hc : Γ ⊢[PRAAx] le (RHContourShortReady.floor w q A C) B)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (GaussianRootSchedule.binaryLength b+r) (A*RHContourTaylorPayment.scale w B))
    (he : Γ ⊢[PRAAx] le
      (RHContourMellinPayment.cost (size w.J w.H) (bits q b r) (RHContourShortReady.digits w B C (bits q b r))) e)
    (hw : Γ ⊢[PRAAx] le W (weight C (bits q b r))) :
    let g := fixed q d b r e
    let x := base (var 0 : PTm 1)
    let l := bits q b r
    let N := panels g (cutoff q b r) x
    let m := RHContourShortReady.digits w B C l
    Γ ⊢[PRAAx] ready g N x (degree w B) (size w.J w.H) l m ⋏
      le m (scalarAt g.logClock x) ⋏
      le (N*(W*num 11)) (nodeDen g x*unit m) ⋏
      le (N*(W*num 5)*demand w.J w.H w.f (RHContourShiftContinuation.seedPrecision w B))
        (nodeDen g x*unit m) := by
  have h := RHContourQueryReady.paid (Γ := Γ) q d b r e (var 0) zero zero w B C A W
  simp only [scalarAt_var] at h
  exact h hc hb ha he hw

private theorem stable (u v : RHContourWindow.Window 1) (q C A T : PTm 1)
    (hj : u.J = v.J) (hh : u.H = v.H) (hs : u.S = v.S) (hf : u.f = v.f) :
    RHContourShortReady.floor u q (slope u.S u.J u.H u.f A T) C =
    RHContourShortReady.floor v q (slope v.S v.J v.H v.f A T) C := by
  simp only [RHContourShortReady.floor,RHContourTubeContinuation.T,hj,hh,hs,hf]

namespace Request

variable (r : Request)

def frame := (Plan.mk r.N r.y zero zero zero zero).frame
def initial := window r.frame zero zero zero
def d := r.frame.d
def floor := RHContourShortReady.floor r.initial modulus
  (slope r.initial.S r.initial.J r.initial.H r.initial.f r.A r.T) r.C

def plan : Plan 1 :=
  let w := r.initial
  ⟨r.N,r.y,r.K,r.κ,r.B*cost w.J w.H w.f w.r0,reserve modulus r.d w.J w.H w.f r.A r.T⟩

def w := r.plan.model zero
def factor := slope r.w.S r.w.J r.w.H r.w.f r.A r.T
def b := RHContourQueryMesh.mesh r.w r.plan.B
def m := digits r.w.J r.w.H r.w.f r.A r.T (RHContourShiftContinuation.seedPrecision r.w r.plan.B)
def l := bits modulus r.b (succ r.m)
def accuracy := RHContourShortReady.digits r.w r.plan.B r.C r.l
def clock := RHContourMellinPayment.cost (size r.w.J r.w.H) r.l r.accuracy +
  succ (comparisonBits modulus r.m) + r.extra

def grid := fixed modulus r.d r.b (succ r.m) r.clock
def x := base (var 0 : PTm 1)
def count := panels r.grid (cutoff modulus r.b (succ r.m)) x
def rule : Rule 1 := ⟨r.grid,r.K,r.κ,r.B,r.plan.R,r.count,x,r.p⟩

theorem stages : Γ ⊢[PRAAx] guards modulus r.d r.w.J r.plan.k r.plan.L r.m := by
  ipra_rcases r.plan.both_clocks (Γ := Γ) as ⟨hk,hL⟩
  exact RHContourQueryStages.paid modulus r.d r.w.J r.w.H r.w.f r.A r.T r.plan.digits r.plan.k hk hL

theorem height (hN : Γ ⊢[PRAAx] le (num 100) r.N) : Γ ⊢[PRAAx] le one r.w.S := by
  have h := r.rule.geometry r.N r.y hN
  exact le_trans h.andE₁ h.andE₂.andE₁

theorem sufficient (hc : Γ ⊢[PRAAx] le r.floor r.B) :
    Γ ⊢[PRAAx] le (RHContourShortReady.floor r.w modulus r.factor r.C) r.plan.B := by
  rw [show RHContourShortReady.floor r.w modulus r.factor r.C = r.floor from
    stable r.w r.initial modulus r.C r.A r.T rfl rfl rfl rfl]
  exact le_trans hc (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left r.B (cost_positive r.initial.J r.initial.H r.initial.f r.initial.r0)))

theorem paid (W : PTm 1) (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hc : Γ ⊢[PRAAx] le r.floor r.B) (hw : Γ ⊢[PRAAx] le W (weight r.C r.l)) :
    Γ ⊢[PRAAx] ready r.grid r.count x (degree r.w r.plan.B) (size r.w.J r.w.H) r.l r.accuracy ⋏
      le r.accuracy (scalarAt r.grid.logClock x) ⋏
      le (r.count*(W*num 11)) (nodeDen r.grid x*unit r.accuracy) ⋏
      le (r.count*(W*num 5)*demand r.w.J r.w.H r.w.f (RHContourShiftContinuation.seedPrecision r.w r.plan.B))
        (nodeDen r.grid x*unit r.accuracy) := by
  have hS := r.height hN
  have hb := le_trans Common.one_le_two (RHContourQueryMesh.large r.w r.plan.B hS)
  have ha := RHContourQueryPrecision.mesh_paid r.w r.plan.B r.A r.T hS
  exact at_base modulus r.d r.b (succ r.m) r.clock r.w r.plan.B r.C r.factor W
    (r.sufficient hc) hb ha (le_trans (le_add_right _ _) (le_add_right _ _)) hw

theorem degree_paid (hN : Γ ⊢[PRAAx] le (num 100) r.N) (hc : Γ ⊢[PRAAx] le r.floor r.B) :
    Γ ⊢[PRAAx] le (RHContourMellinTaylor.order (size r.w.J r.w.H) r.l r.accuracy)
      (degree r.w r.plan.B) :=
  (r.paid zero hN hc (zero_le _)).andE₁.andE₂.andE₂.andE₂

end Request

#print axioms Request.stages
#print axioms Request.height
#print axioms Request.sufficient
#print axioms Request.paid
#print axioms Request.degree_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule
