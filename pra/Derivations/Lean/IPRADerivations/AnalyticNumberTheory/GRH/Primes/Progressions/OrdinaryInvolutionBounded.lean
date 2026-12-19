import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrior
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryComparison

/-! Price the complex query with bounds on the barrier and real
centre. The centre can be filled in after computing the mesh and
the real precision. All subsequent clock increments are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryChoice (frame)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionRealChoice (priorCost regular_of_bounds)
open OrdinaryInvolutionVertexEndpoint (comparisons)
open RHContourMellinExplicitCompare (cost)
open RHContourQueryIntegralClocks (barrier)
open RHContourQueryReserve (reserve)
open RHContourRowBound (amount)
open RationalGaussianEmbedding (axis)

structure Data where
  N : PTm 1
  y : PTm 1
  K : PTm 1
  U : PTm 1
  V : PTm 1
  A : PTm 1

namespace Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def seed : Request :=
  let r := frame a.N a.y a.K zero
  { r with C := amount a.U a.V
           A := RHContourQueryModel.cost modulus r.d r.initial.J
           T := cost a.U a.V }

def base : Request :=
  { a.seed with B := a.seed.floor + (two*(one+a.A)+one+priorCost a.N a.y a.U a.V) }

def extra := reserve modulus a.base.b a.base.m
def clock := barrier modulus a.base.b a.base.m + a.base.accuracy

variable (κ e p : PTm 1)

def query := a.base.retime κ e p

theorem budget (he : Γ ⊢[PRAAx] le a.extra e) (hp : Γ ⊢[PRAAx] le a.clock p) :
    let r := a.query κ e p
    Γ ⊢[PRAAx] le r.floor r.B ⋏ le (two*(one+a.A)+one) r.B ⋏
      le (reserve modulus r.b r.m) r.extra ⋏ le (barrier modulus r.b r.m) r.p ⋏
      le r.accuracy r.p := by
  intro r
  have eq : r.floor = a.seed.floor := by
    simp only [r,query,Request.retime,base,Request.floor,Request.initial,Request.frame]
  have mesh := a.base.retime_mesh κ e p
  have same := a.base.retime_accuracy κ e p
  unfold r query
  rw [show (a.base.retime κ e p).floor = a.seed.floor from eq,mesh.1,mesh.2,same]
  ipra_split!
  · exact le_add_right _ _
  · exact le_trans (le_add_right _ _) (le_add_left _ _)
  · exact he
  · exact le_trans (le_add_right _ _) hp
  · exact le_trans (le_add_left _ _) hp

theorem regular (hU : Γ ⊢[PRAAx] bounded a.K a.U one) (hV : Γ ⊢[PRAAx] bounded κ a.V one) :
    Γ ⊢[PRAAx] (a.query κ e p).rule.regular a.N a.y :=
  regular_of_bounds (a.query κ e p) a.U a.V hU hV
    (le_trans (le_add_left _ _) (le_add_left _ _))

theorem vertices (hN : Γ ⊢[PRAAx] le (num 100) a.N)
    (hK : Γ ⊢[PRAAx] axis a.K) (hκ : Γ ⊢[PRAAx] axis κ)
    (hU : Γ ⊢[PRAAx] bounded a.K a.U one) (hV : Γ ⊢[PRAAx] bounded κ a.V one)
    (he : Γ ⊢[PRAAx] le a.extra e) (hp : Γ ⊢[PRAAx] le a.clock p) :
    Γ ⊢[PRAAx] comparisons (a.query κ e p).rule a.N a.y := by
  let r := a.query κ e p
  ipra_rcases a.budget κ e p he hp as ⟨hc,_,mesh,bar,_⟩
  have model : Γ ⊢[PRAAx] le (RHContourQueryModel.cost modulus r.d r.w.J) r.A := by
    let b := frame a.N a.y a.K zero
    have shared (u v : Request) (hN : u.N = v.N) (hy : u.y = v.y) :
        RHContourQueryModel.cost modulus u.d u.w.J = RHContourQueryModel.cost modulus v.d v.initial.J := by
      have eq : u.frame = v.frame := by unfold Request.frame; rw [hN, hy]
      change RHContourQueryModel.cost modulus u.frame.d u.frame.J =
        RHContourQueryModel.cost modulus v.frame.d v.frame.J
      rw [eq]
    rw [show RHContourQueryModel.cost modulus r.d r.w.J = r.A from shared r b rfl rfl]
    exact le_refl _
  exact r.compare_of_bounds a.U a.V hU hV hN hc model (le_refl _) (le_refl _) mesh bar hK hκ

end Data

#print axioms Data.budget
#print axioms Data.regular
#print axioms Data.vertices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
