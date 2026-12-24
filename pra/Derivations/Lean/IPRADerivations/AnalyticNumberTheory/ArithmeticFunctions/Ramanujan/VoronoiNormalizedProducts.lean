import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiReaderProducts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowInverse

/-! # Principal products from normalized split rows

A single column on which every unit row takes the value one modulo q
detects the row at one. With at least m unit rows the same column
supplies the left inverse used by the reader. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open Totient (phi)
open ModularArithmetic.Jacobi (splitRows normalized normalized_live rowInverse row_inverse)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt PairLabels store readerOp)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq identityMat integralRect matMul)
open RationalMatrixValuation (modAt eqAt)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {D : PRAModel} {x : D.V} {q h M E e T m H X C d y : PTm 1}
variable {V f : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem normalized_products (c : PTm 1) (b : ReductionAt D x E e m C d)
    (labels : PairLabels D x E e m C f g y L)
    (hq : prime q ∈ theory D x) (hh : le one h ∈ theory D x)
    (level : (pred q ≐ h*M) ∈ theory D x) (large : lt C q ∈ theory D x)
    (hm : le two M ∈ theory D x) (size : le m (phi M) ∈ theory D x)
    (reg : inRegAlg E e m T ∈ theory D x) (ht : integerRect T m m ∈ theory D x)
    (period : matEq (power T m M) (identityMat m) m m ∈ theory D x)
    (hx : integralRect q X m one ∈ theory D x) (rows : splitRows q h M T m H ∈ theory D x)
    (norm : normalized q M H X m ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f (store m C one e) y) y) ≐
      inst2 f (store m C one e) y) ∈ theory D x) :
    principalProducts V (readerOp g) (placeReader f) q h M c (placeData q h T m E C y)
      (pairT (inst2 f (store m C one e) y) y) ∈ theory D x := by
  let R := rowInverse q h M T X m H
  have left : (integralRect q R m M ⋏
      modAt q one (matMul R H m M m) (identityMat m) m m) ∈ theory D x := by
    ipra_derive [hq,hh,level,size,ht,hx,rows,norm]
    have inv := row_inverse hq hh level size ht hx rows norm
    exact .andI inv.andE₁ (eqAt hq inv.andE₂)
  have s : SplitProjectors D x q h M E e T m H R :=
    ⟨hq,hh,level,reg,ht,rows,left.1,left.2⟩
  refine s.reader_products c b labels large hm period ?_ origin
  ipra_derive [hq,hm,hx,norm]
  exact normalized_live hq hm hx norm

#print axioms normalized_products

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
