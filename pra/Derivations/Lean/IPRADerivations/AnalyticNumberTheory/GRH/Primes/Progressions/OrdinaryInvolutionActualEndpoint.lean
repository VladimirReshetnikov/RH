import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActual

/-! Reduce ordinary RH to terminal observations for two explicitly
centred requests. The precision and the anchor are computed in that
order. Neither request takes a centre or a vertex estimate as input. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionVertexEndpoint (comparisons rh_of_vertex_estimates)
open RHContourAnchorPayment (padding)
open RHEndpointUnit (cutoff unitContext)

structure Parameters where
  W : PTm 1
  D : PTm 1
  c : PTm 1
  t : PTm 1
  F : PTm 1
  P₀ : PTm 1
  A : PTm 1

namespace Parameters

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)

def stage :=
  let a := basis N y s.A
  padding modulus a.base.d a.base.w.J + s.t

def actual :=
  (basis N y s.A).actual s.W s.D s.c (s.stage N y) s.F s.P₀

def test (G : PTm 3) :=
  let r := s.actual N y
  let P := (basis N y s.A).level s.W s.D s.c (s.stage N y) s.F s.P₀
  r.terminalTest s.W s.D s.c P (r.longGrid (r.initialLength s.W s.D s.c P)) G s.A

theorem estimates (G : PTm 3) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hw : Γ ⊢[PRAAx] le one s.W) (hd : Γ ⊢[PRAAx] le one s.D)
    (last : Γ ⊢[PRAAx] s.test N y G) :
    let r := s.actual N y
    Γ ⊢[PRAAx] r.rule.regular N y ⋏ r.rule.covers N y ⋏ comparisons r.rule N y := by
  let a := basis N y s.A
  let u := s.stage N y
  let κ := a.centre s.W s.D s.c u s.F s.P₀
  ipra_rcases barrier (Γ := Γ) as ⟨hK,hU⟩
  ipra_rcases real_centre N y s.A s.W s.D s.c s.t s.F s.P₀ hN as ⟨hκ,hV,_⟩
  exact a.estimates s.W s.D s.c u s.F s.P₀ κ G hN hK hκ hU hV hw hd last

end Parameters

structure Inputs (y : PTm 1) where
  s : Parameters
  G : PTm 3
  start : unitContext ⊢[PRAAx] le one s.W
  refinement : unitContext ⊢[PRAAx] le one s.D
  terminal : unitContext ⊢[PRAAx] s.test cutoff y G

def Inputs.vertex {y : PTm 1} (a : Inputs y) : OrdinaryInvolutionVertexEndpoint.Inputs y := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left _ _
  have h := a.s.estimates cutoff y a.G hn a.start a.refinement a.terminal
  exact ⟨(a.s.actual cutoff y).rule,h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂⟩

theorem rh_of_terminal_observations (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_vertex_estimates a.vertex b.vertex

#print axioms Parameters.estimates
#print axioms rh_of_terminal_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
