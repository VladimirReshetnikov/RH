import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGenerator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSplitTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTable

/-! # Supplying the split table to the Voronoi graph tests

At a model point satisfying the generator's context, use the explicit
table of unit rows. Only the size and cutoff conditions on the split
prime and the conductor are needed in addition to the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Totient (phi)
open ModularArithmetic.Jacobi (splitTable splitTable_spec splitRows normalized)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator SplitGenerator)

variable {D : PRAModel} {x : D.V} {Γ : List (Fm PTm 1)} {q h M C : PTm 1}
variable {A : TraceOrder 1} {G : RowGenerator 1}

theorem SplitAt.of_generator (ctx : Uses (theory D x) Γ) (gen : SplitGenerator Γ q M A G)
    (hq : Primes.prime q ∈ theory D x) (hh : le one h ∈ theory D x)
    (level : (pred q ≐ h*M) ∈ theory D x) (big : lt C q ∈ theory D x)
    (hm : le two M ∈ theory D x) (size : le A.dim (phi M) ∈ theory D x) :
    SplitAt D x q h M A.E A.a G.T A.dim (splitTable G.F q h M A.dim G.z) G.X C := by
  let H := splitTable G.F q h M A.dim G.z
  have rows := of_derivation ctx gen.rows
  have table : (splitRows q h M G.T A.dim H ⋏ normalized q M H G.X A.dim) ∈ theory D x := by
    ipra_derive [hq,hh,level,rows]
    exact splitTable_spec hq hh level rows
  exact ⟨hq,hh,level,big,hm,size,of_derivation ctx gen.regular,of_derivation ctx gen.integer,
    of_derivation ctx gen.period,of_derivation ctx gen.column,table.1,table.2⟩

#print axioms SplitAt.of_generator

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
