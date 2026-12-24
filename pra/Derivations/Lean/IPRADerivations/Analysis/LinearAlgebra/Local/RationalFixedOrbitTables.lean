import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialCycle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRigidity

/-! # Eliminating a fixed ratio by rotation and cross multiplication -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory rotateBox)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_right)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
open RationalCyclicProduct (respects_at)
variable {A B : PTm 3}

/-- Cross multiplication eliminates a fixed ratio. No condition on the two
total exponents is needed before the rotation. -/
theorem fixed_orbit_cross (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x) :
    matEq (orbitMonomial V (A + rotateBox B (pred n)) p.E p.e S p.d q n (var 0))
      (orbitMonomial V (B + rotateBox A (pred n)) p.E p.e S p.d q n (var 0))
      p.d one ∈ theory M x := by
  ipra_derive [hp,ord := t.source,act := t.action,fixed := a.fixed,
    ra := t.cycle_product V A q,rb := t.cycle_product V B q,
    l := t.orbitMonomial_add V A (rotateBox B (pred n)) q n (var 0),
    r := t.orbitMonomial_add V B (rotateBox A (pred n)) q n (var 0)]
  have comm := ord.andE₁.andE₁
  have rotated := matEq_trans (matMul_congr_right S p.d p.d one hp)
    (respects_at comm act v (orbitMonomial V B p.E p.e S p.d q n (var 0)))
  ipra_alg_expr comm with [hp,rotated,fixed,ra,rb,l,r]
  rw [l,r,← ra,← rb,rotated,fixed,hp]
  ring

theorem OrbitGapBound.fixed_cross {H : PTm 2} (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x)
    (i j : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (inst3 A i j (var 0) + inst3 (rotateBox B (pred n)) i j (var 0) ≐
      inst3 B i j (var 0) + inst3 (rotateBox A (pred n)) i j (var 0)) ∈ theory M x := by
  have eq := b.rigid t (by
    ipra_derive [ra := t.cycle_sum A q,rb := t.cycle_sum B q,
      l := box_add M x A (rotateBox B (pred n)) n q,
      r := box_add M x B (rotateBox A (pred n)) n q]
    exact ipra_chain [l,← congrAdd (.eqRefl _) rb,add_comm _ _,congrAdd (.eqRefl _) ra,← r])
    (fixed_orbit_cross t a hp) i j hi hj
  simpa only [inst3,PTm.subst_add] using eq

#print axioms fixed_orbit_cross
#print axioms OrbitGapBound.fixed_cross

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
