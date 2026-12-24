import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCompression
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRigidity

/-! # Compression into a bounded pair of exponent tables -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory inst3_monus box_monus_eq)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- The two relations checked by a candidate pair of exponent tables. -/
structure OrbitWitness (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1)
    (V : PTm 2) (A B : PTm 3) (v z : PTm 1) : Prop where
  weight : (boxSum A n q z ≐ boxSum B n q z) ∈ theory M x
  product : matEq (orbitMonomial V A p.E p.e S p.d q n z)
    (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n z)) p.d one ∈ theory M x

theorem OrbitWitness.balanced (h : OrbitWitness M x p S n q V A B v (var 0)) :
    BalancedOrbit M x p S n q V v := ⟨A,B,h.weight,h.product⟩

theorem BalancedOrbit.compressed (h : BalancedOrbit M x p S n q V v)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q) (a : UnitColumn M x p v)
    (b : OrbitGapBound M x p S n q V H) :
    ∃ A B, OrbitWitness M x p S n q V A B v (var 0) ∧
      ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
        lt (inst3 A i j (var 0)) (succ (inst2 H v (var 0))) ∈ theory M x ∧
        lt (inst3 B i j (var 0)) (succ (inst2 H v (var 0))) ∈ theory M x := by
  obtain ⟨A,B,ht,hp⟩ := h
  refine ⟨monus A B,monus B A,⟨box_monus_eq ht,u.compress_product t hp⟩,?_⟩
  intro i j hi hj
  obtain ⟨l,r⟩ := b a ht hp i j hi hj
  simp only [inst3_monus]
  exact ⟨ipra_fact [l] => Order.lt_succ_of_le l,ipra_fact [r] => Order.lt_succ_of_le r⟩

#print axioms OrbitWitness.balanced
#print axioms BalancedOrbit.compressed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
