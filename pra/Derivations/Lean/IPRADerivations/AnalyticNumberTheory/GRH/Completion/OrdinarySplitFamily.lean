import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSplitFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleConductor
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeNumerals

/-! # Split fields for the ordinary twist and coefficient prime

Start from the conductor with base modulus 18480 and adjoin the moving
prime and the coefficient prime power. The two primes can coincide or
divide the original conductor, and the last exponent may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinarySplitFamily

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open DescendingPrimeFactors (Conductor)
open PrimeNumerals (p3 p5 p7 p11)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriodExponent)
open SpreadNeighborOrdinaryConductor (tower_conductor)

variable {D : PRAModel} {x : D.V} {d p : PTm 1}

theorem factored (u : PTm 1) : Conductor D x (conductor (num 18480) u) := by
  let s := fieldExponent u
  let e := placePeriodExponent s
  have c : Conductor D x (pw (num 2) (succ (succ (succ (succ s))))) :=
    Conductor.binary (succ (succ s))
  have c3 := c.mul_power (succ (succ e)) (of_derivation Uses.nil p3)
  have c5 := c3.mul_prime (of_derivation Uses.nil p5)
  have c7 := c5.mul_prime (of_derivation Uses.nil p7)
  refine (c7.mul_prime (of_derivation Uses.nil p11)).congr ?_
  ipra_derive []
  refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
  unfold SpreadNeighborOrdinaryConductor.conductor SpreadNeighborOrdinaryConductor.odd
  ipra_ring

theorem split_family (u k : PTm 1) (hd : Primes.prime d ∈ theory D x)
    (hp : Primes.prime p ∈ theory D x) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Voronoi.SplitFamily D x (conductor (num 18480) u*d*pw p k) A G :=
  Voronoi.split_family (((factored u).mul_prime hd).mul_power k hp)

#print axioms factored
#print axioms split_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinarySplitFamily
