import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLongGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealLength

/-! Reduce ordinary RH to two real disk tests. Each test uses absolute
values of the signed coefficients on a source long enough for the
largest window. All shorter complex queries use the original source.
No bound on the complex contour is an input to this reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRealChoice

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionVertexEndpoint (comparisons rh_of_vertex_estimates)
open PrimeRemainderDyadicLaplaceQuadrature (nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourRealClocks (largest)
open RHContourRealLength (level contained)
open RHEndpointUnit (cutoff unitContext)
open RationalGaussianEmbedding (axis)

namespace Parameters

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)

def L :=
  let r := s.request N y
  let P := s.P N y
  let h := r.realGrid s.W s.D s.c P
  r.l + succ (level h s.c (r.duration s.W s.D) P (var 0))

def source := (s.request N y).longGrid (s.L N y)

theorem enough :
    let r := s.request N y
    let P := s.P N y
    let h := r.realGrid s.W s.D s.c P
    Γ ⊢[PRAAx] le (largest h s.c (r.duration s.W s.D) P (var 0))
      (panels (s.source N y) (unit (s.L N y)) Request.x) := by
  intro r P h
  refine contained _ _ _ _ _ _ _ _ ?_ (le_add_left _ _)
  unfold nodeDen
  rw [scalarAt_var]
  exact .eqRefl _

theorem on_vertices (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hK : Γ ⊢[PRAAx] axis s.K) (hκ : Γ ⊢[PRAAx] axis s.κ) :
    Γ ⊢[PRAAx] comparisons (s.request N y).rule N y :=
  OrdinaryInvolutionQueryChoice.compare N y s.K s.κ (s.B N y) s.meshExtra (s.p N y)
    hN (le_add_right _ _) (s.barrier N y) hK hκ

theorem on_contour (G : PTm 3) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hK : Γ ⊢[PRAAx] axis s.K) (hκ : Γ ⊢[PRAAx] axis s.κ)
    (hw : Γ ⊢[PRAAx] le one s.W) (hd : Γ ⊢[PRAAx] le one s.D)
    (disks : Γ ⊢[PRAAx] s.test N y (s.source N y) G) :
    Γ ⊢[PRAAx] (s.request N y).rule.covers N y :=
  s.cover N y (s.source N y) G hN hK hκ hw hd
    ((s.request N y).slacks_long (s.L N y) hN hK hκ (le_add_right _ _)) disks

end Parameters

structure Inputs (y : PTm 1) where
  s : Parameters
  G : PTm 3
  realK : unitContext ⊢[PRAAx] axis s.K
  realκ : unitContext ⊢[PRAAx] axis s.κ
  start : unitContext ⊢[PRAAx] le one s.W
  refinement : unitContext ⊢[PRAAx] le one s.D
  disks : unitContext ⊢[PRAAx] s.test cutoff y (s.source cutoff y) G

def Inputs.vertex {y : PTm 1} (a : Inputs y) : OrdinaryInvolutionVertexEndpoint.Inputs y :=
  let hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  ⟨(a.s.request cutoff y).rule, a.s.regular cutoff y,
    a.s.on_contour cutoff y a.G hn a.realK a.realκ a.start a.refinement a.disks,
    a.s.on_vertices cutoff y hn a.realK a.realκ⟩

theorem rh_of_real_disks (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_vertex_estimates a.vertex b.vertex

#print axioms Parameters.enough
#print axioms Parameters.on_vertices
#print axioms Parameters.on_contour
#print axioms rh_of_real_disks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRealChoice
