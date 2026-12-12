import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryRule

/-! Read the degree, precision and mesh of the ordinary vertex rule
through the weighted budget used to choose the split stage. The real
envelope still uses the original unweighted bound. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

open_ipra
open OrdinaryInvolutionMellinEndpoint (Rule)
open OrdinaryInvolutionMellinTable (limit)
open OrdinaryInvolutionVertexEndpoint (comparisons)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourMellinWindow (polynomial)
open RHContourQueryMesh (mesh)
open RHContourRoundedSeed (vertices)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourWindow (Window)

variable {Γ : List (Fm PTm 1)}

/-- All downstream computations use the same already weighted cap. -/
def modelTable (g : Grid) (w : Window 1) (N x p D : PTm 1) :=
  polynomial g (degree w D) N x p w.C w.E w.K w.κ w.f w.r0

def box (g : Grid) (w : Window 1) (N x p D B : PTm 1) :=
  RHContourEnvelope.covers w.J w.C w.E w.H (modelTable g w N x p D) B

def samples (g : Grid) (w : Window 1) (N x p D : PTm 1) :=
  vertices w.J (mesh w D) w.H (modelTable g w N x p D) w.K w.C w.E w.κ w.f w.Ru w.Rt
    (seedPrecision w D)

private theorem read (a : Rule 1) (N y : PTm 1) (w : Window 1) (D : PTm 1)
    (hw : a.window N y = w) (hd : limit w a.B = D) :
    a.covers N y = box a.g w a.size a.x a.p D a.B ∧
    comparisons a N y = samples a.g w a.size a.x a.p D := by
  subst w D
  exact ⟨rfl,rfl⟩

private theorem same_cost (u v : Window 1) (B : PTm 1)
    (hj : u.J = v.J) (hh : u.H = v.H) (hf : u.f = v.f) :
    limit u B = limit v B := by
  simp only [limit,Window.r0,hj,hh,hf]

namespace Request

variable (r : Request)

theorem weighted : limit r.w r.B = r.plan.B :=
  same_cost r.w r.initial r.B rfl rfl rfl

theorem window_eq : r.rule.window r.N r.y = r.w := rfl

theorem cover (h : Γ ⊢[PRAAx] box r.grid r.w r.count x r.p r.plan.B r.B) :
    Γ ⊢[PRAAx] r.rule.covers r.N r.y := by
  rw [(read r.rule r.N r.y r.w r.plan.B r.window_eq r.weighted).1]
  exact h

theorem vertices (h : Γ ⊢[PRAAx] samples r.grid r.w r.count x r.p r.plan.B) :
    Γ ⊢[PRAAx] comparisons r.rule r.N r.y := by
  rw [(read r.rule r.N r.y r.w r.plan.B r.window_eq r.weighted).2]
  exact h

end Request

#print axioms Request.cover
#print axioms Request.vertices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule
