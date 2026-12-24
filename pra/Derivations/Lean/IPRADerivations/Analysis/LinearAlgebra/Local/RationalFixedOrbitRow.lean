import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPadding
import IPRADerivations.Foundations.GeneratedModels.BoxFirstWeight
import IPRADerivations.Core.LinearCombination

/-! # Reducing fixed ratios of products to the first row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox firstWeight box_sum_difference box_difference_at)
open RationalCyclicProduct (orbitProduct)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

theorem OrbitGapBound.fixed_weight (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x) :
    (boxSum A n q (var 0) + n * firstWeight B q (var 0) ≐
      boxSum B n q (var 0) + n * firstWeight A q (var 0)) ∈ theory M x :=
  box_sum_difference (b.fixed_difference t a hp)

theorem OrbitGapBound.equal_first (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x)
    (ht : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x) :
    (firstWeight A q (var 0) ≐ firstWeight B q (var 0)) ∈ theory M x := by
  ipra_derive [ht,e := t.succ_pred,h := b.fixed_weight t a hp]
  apply Common.mul_cancel_eq e
  ipra_lc natEq ht - natEq h

theorem OrbitGapBound.fixed_products (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x) :
    matEq (algMul p.E p.d (orbitMonomial V A p.E p.e S p.d q n (var 0))
        (orbitProduct p.E p.e S p.d (monomial V B p.E p.e p.d q zero (var 0)) n))
      (algMul p.E p.d (orbitMonomial V B p.E p.e S p.d q n (var 0))
        (orbitProduct p.E p.e S p.d (monomial V A p.E p.e p.d q zero (var 0)) n))
      p.d one ∈ theory M x := by
  have eq := orbitMonomial_congr p.E p.e S p.d V (k := n) (q := q)
    (fun i j hi hj => box_difference_at (b.fixed_difference t a hp i j hi hj))
  have rep (D : PTm 3) := orbitMonomial_repeat (M := M) (x := x) V D p.E p.e S p.d q n
  ipra_derive [eq,ord := t.source,ra := rep A,rb := rep B,
    l := t.orbitMonomial_add V A (padBox B zero) q n (var 0),
    r := t.orbitMonomial_add V B (padBox A zero) q n (var 0)]
  ipra_alg_expr ord.andE₁.andE₁ with [eq,l,r,ra,rb]
  rw [← rb,← ra,← l,← r,eq]

#print axioms OrbitGapBound.fixed_weight
#print axioms OrbitGapBound.equal_first
#print axioms OrbitGapBound.fixed_products

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
