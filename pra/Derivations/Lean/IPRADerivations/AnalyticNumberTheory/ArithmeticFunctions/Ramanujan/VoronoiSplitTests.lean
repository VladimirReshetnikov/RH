import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiGraphTests
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiNormalizedProducts

/-! # Divisibility from a split matrix and one-point graph bounds

The row system determines the principal products. The label graph
bounds identify the signed coefficients and detect one multiple of
the preceding prime power. Both calculations use the same program
for reading a single place. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BoundedClasses (graphBound)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd)
open Primes (prime)
open Totient (phi)
open ModularArithmetic.Jacobi (splitRows normalized)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt PairLabels store readerOp)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq identityMat integralRect)
open RationalStarAlgebraTraceForm (inRegAlg)

structure SplitAt (D : PRAModel) (x : D.V) (q h M E e T m H X C : PTm 1) : Prop where
  prime : prime q ∈ theory D x
  pos : le one h ∈ theory D x
  level : (pred q ≐ h*M) ∈ theory D x
  large : lt C q ∈ theory D x
  two_le : le two M ∈ theory D x
  size : le m (phi M) ∈ theory D x
  regular : inRegAlg E e m T ∈ theory D x
  integral : integerRect T m m ∈ theory D x
  period : matEq (power T m M) (identityMat m) m m ∈ theory D x
  column : integralRect q X m one ∈ theory D x
  rows : splitRows q h M T m H ∈ theory D x
  norm : normalized q M H X m ∈ theory D x

variable {D : PRAModel} {x : D.V} {q h M E e T m H X C d y p k v r t : PTm 1}
variable {V f : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem SplitAt.tests (s : SplitAt D x q h M E e T m H X C) (c : PTm 1) (F : ZB)
    (b : ReductionAt D x E e m C d) (labels : PairLabels D x E e m C f g y L)
    (hp : Primes.prime p ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f (store m C one e) y) y) ≐
      inst2 f (store m C one e) y) ∈ theory D x)
    (law : preservesAdd V (readerOp g) (pairT (inst2 f (store m C one e) y) y) ∈ theory D x)
    (period : let w := pairT (inst2 f (store m C one e) y) y
              (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x)
    (ht : dvd (pw p k) t ∈ theory D x)
    (witness : graphBound V (pw p (succ k)) (pairT (inst2 f (store m C one e) y) y) r t ∈ theory D x)
    (miss : neg (r ≐ inst2 V zero (pairT (inst2 f (store m C one e) y) y)) ∈ theory D x)
    (graphs : graphTests V (placeReader f) F M (pw p (succ k)) v (placeData q h T m E C y)
      (pairT (inst2 f (store m C one e) y) y) ∈ theory D x) :
    primeZeros F q h M (pw p (succ k)) c v ∈ theory D x := by
  have prod := normalized_products c b labels s.prime s.pos s.level s.large s.two_le s.size
    s.regular s.integral s.period s.column s.rows s.norm origin
  ipra_derive [hp,law,period,ht,witness,miss,graphs,prod]
  exact tests_of_graphs V (readerOp g) (placeReader f) F hp law period ht witness miss graphs prod

#print axioms SplitAt.tests

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
