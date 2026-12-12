import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMellinEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRoundedSeed

/-! Use a finite mesh to start the ordinary RH continuation. Both
mesh bounds and both Taylor orders are computed from the same rule
before the vertex indices are quantified. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionVertexEndpoint

open_ipra
open FarRightLinks (natural_inverse)
open OrdinaryInvolutionMellinEndpoint (Rule rh_of_analytic)
open OrdinaryInvolutionMellinTable (limit digits table_length estimates_of_seed)
open OrdinaryInvolutionShiftEndpoint (analytic)
open RHContourContinuation (residue_bound)
open RHContourRoundedSeed (vertices seed_of_vertices)
open RHContourSeedTransfer (resolution)
open RHContourWindow (Window)
open RHContourWindowWeight (right_disk_of_cap)
open RHEndpointUnit (cutoff unitContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mesh (w : Window n) (B : PTm n) :=
  resolution w.S (limit w B) w.Ru w.Rt w.Bc (limit w B) (digits w B)

def comparisons (r : Rule n) (N y : PTm n) : Fm PTm n :=
  let w := r.window N y
  vertices w.J (mesh w r.B) w.H (r.polynomial N y) w.K w.C w.E w.κ w.f w.Ru w.Rt (digits w r.B)

theorem upper (r : Rule n) (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (poly : Γ ⊢[PRAAx] r.regular N y)
    (cap : Γ ⊢[PRAAx] r.covers N y) (points : Γ ⊢[PRAAx] comparisons r N y) :
    let a := r.plan N y
    Γ ⊢[PRAAx] analytic (a.model (r.polynomial N y)) a.B := by
  intro a
  let w := r.window N y
  ipra_rcases r.geometry N y hN as ⟨hE,hES,hC,left,hX,hU,far⟩
  have hS := le_trans hE hES
  refine estimates_of_seed r.g w r.size r.x r.p r.B hE hES hC left hX hU poly cap ?_
  intro right
  exact seed_of_vertices w.J w.H w.S (r.polynomial N y) _ w.K w.C w.E w.κ w.f
    w.Ru w.Rt r.B w.Bc (limit w r.B) (mesh w r.B) (digits w r.B)
    hS hE hC (natural_inverse _) (table_length r.g w r.size r.x r.p r.B)
    right far (residue_bound w) (right_disk_of_cap _ _ _ _ _ hS poly) (le_refl _) points

structure Inputs (y : PTm 1) where
  rule : Rule 1
  regular : unitContext ⊢[PRAAx] rule.regular cutoff y
  covers : unitContext ⊢[PRAAx] rule.covers cutoff y
  vertices : unitContext ⊢[PRAAx] comparisons rule cutoff y

theorem rh_of_vertex_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_analytic a.rule b.rule (upper _ _ _ hn a.regular a.covers a.vertices)
    (upper _ _ _ hn b.regular b.covers b.vertices)

#print axioms upper
#print axioms rh_of_vertex_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionVertexEndpoint
