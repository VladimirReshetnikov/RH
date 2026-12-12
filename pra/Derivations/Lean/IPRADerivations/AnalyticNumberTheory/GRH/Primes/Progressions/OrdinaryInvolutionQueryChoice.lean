import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryVertices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicitCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryIntegralClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound

/-! Choose the static error numerators and the mesh reserve in order.
The envelope is chosen after its lower bound, the extra refinement
after the mesh, and the kernel clock after the grid. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryChoice

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open RHContourMellinExplicitCompare (cost)
open RHContourQueryIntegralClocks (barrier)
open RHContourQueryReserve (reserve)
open RHContourRowBound (size constant)

variable {Γ : List (Fm PTm 1)} (N y K κ B e p : PTm 1)

def frame : Request := ⟨N,y,K,κ,zero,zero,zero,zero,zero,zero⟩

def initial : Request :=
  let a := frame N y K κ
  ⟨N,y,K,κ,B,constant K κ,RHContourQueryModel.cost modulus a.d a.initial.J,
    cost (size K) (size κ),zero,zero⟩

def floor := (initial N y K κ zero).floor

def threshold :=
  let a := initial N y K κ B
  barrier modulus a.b a.m

def choice : Request :=
  let a := initial N y K κ B
  {a with extra := reserve modulus a.b a.m+e, p := p}

private theorem same_floor (a : Request) (B e p : PTm 1) :
    ({a with B := B, extra := e, p := p} : Request).floor = a.floor := by
  simp only [Request.floor,Request.initial,Request.frame]

private theorem same_mesh (a : Request) (e p : PTm 1) :
    let r : Request := {a with extra := e, p := p}
    r.b = a.b ∧ r.m = a.m := by
  simp only [Request.b,Request.m,Request.w,Request.plan,Request.initial,Request.frame,Request.d,and_self]

theorem floor_eq : (choice N y K κ B e p).floor = floor N y K κ :=
  same_floor (initial N y K κ zero) B _ _

theorem barrier_eq :
    let r := choice N y K κ B e p
    barrier modulus r.b r.m = threshold N y K κ B := by
  let a := initial N y K κ B
  have h := same_mesh a (reserve modulus a.b a.m+e) p
  exact congrArg₂ (barrier modulus) h.1 h.2

theorem funded :
    let r := choice N y K κ B e p
    Γ ⊢[PRAAx] le (reserve modulus r.b r.m) r.extra := by
  let a := initial N y K κ B
  have h := same_mesh a (reserve modulus a.b a.m+e) p
  intro r
  rw [show reserve modulus r.b r.m = reserve modulus a.b a.m from congrArg₂ (reserve modulus) h.1 h.2]
  exact le_add_right _ _

theorem model :
    let r := choice N y K κ B e p
    Γ ⊢[PRAAx] le (RHContourQueryModel.cost modulus r.d r.w.J) r.A := by
  intro r
  let a := frame N y K κ
  rw [show RHContourQueryModel.cost modulus r.d r.w.J = r.A from
    congrArg₂ (RHContourQueryModel.cost modulus) (show r.d = a.d from rfl)
      (show r.w.J = a.initial.J from rfl)]
  exact le_refl _

#print axioms floor_eq
#print axioms barrier_eq
#print axioms funded
#print axioms model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryChoice
