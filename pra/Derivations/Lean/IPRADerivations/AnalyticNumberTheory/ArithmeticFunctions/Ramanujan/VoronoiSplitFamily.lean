import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConductorField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRepresented
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiGenerator

/-! # Uniform reduction and split data for a factored conductor

Choose the field, the generator and the finite quotient cutoff before choosing
a split prime. The table at each eligible prime then gives the local
data used by the Voronoi tests, on the same bounded input domain. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (ReductionAt capacity)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator)
open DescendingPrimeFactors (Conductor)
open ModularArithmetic.Jacobi (splitTable)
open Totient (phi)

structure SplitFamily (D : PRAModel) (x : D.V) (M : PTm 1) (A : TraceOrder 1)
    (G : RowGenerator 1) : Prop where
  degree : (A.dim ≐ phi M) ∈ theory D x
  index : Supported (theory D x) (fun Γ => IndexData Γ A one)
  split : ∀ {q h : PTm 1}, Primes.prime q ∈ theory D x → le one h ∈ theory D x →
    (pred q ≐ h*M) ∈ theory D x → lt (capacity A.dim one) q ∈ theory D x →
    SplitAt D x q h M A.E A.a G.T A.dim (splitTable G.F q h M A.dim G.z) G.X (capacity A.dim one)

variable {D : PRAModel} {x : D.V} {M : PTm 1}

theorem SplitFamily.reduction {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x M A G) : ReductionAt D x A.E A.a A.dim (capacity A.dim one) one := by
  obtain ⟨Γ,uses,data⟩ := f.index.obtain_context
  exact data.reduction_at uses

theorem split_family (c : Conductor D x M) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1), SplitFamily D x M A G := by
  obtain ⟨A,G,build⟩ := c.split_field
  obtain ⟨Γ,ctx,_,make⟩ := build.obtain_context
  have f := make two PhiLower.prime_two
  refine ⟨A,G,of_derivation ctx f.degree,build.map (fun {_} h => h.1),?_⟩
  intro q h hq hh level big
  obtain ⟨Δ,uses,⟨_,gen⟩,pr⟩ := (build.and (Supported.fact hq)).obtain_context
  have atPrime := gen q pr
  exact SplitAt.of_generator uses atPrime.generator hq hh level big c.two_le
    (of_derivation uses atPrime.size)

#print axioms SplitFamily.reduction
#print axioms split_family

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
