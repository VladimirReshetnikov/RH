import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScaleInduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit
import IPRADerivations.Core.Chain

/-! # Rigidity of balanced relations from an exponent bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory scaleBox scaleBox_at box_sum_scaleBox le_of_scaled_gap)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}

/-- A bound on each signed difference for every representation of a unit by
a pair of tables of equal weight. A small representative alone would not
rule out nontrivial relations. -/
def OrbitGapBound (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1)
    (V H : PTm 2) : Prop :=
  ∀ {v : PTm 1} {A B : PTm 3}, UnitColumn M x p v →
    (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x →
    matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x →
    ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      le (monus (inst3 A i j (var 0)) (inst3 B i j (var 0))) (inst2 H v (var 0)) ∈ theory M x ∧
      le (monus (inst3 B i j (var 0)) (inst3 A i j (var 0))) (inst2 H v (var 0)) ∈ theory M x

/-- Scaling a relation by one more than the bound at the identity forces
each of its exponent differences to vanish. -/
theorem OrbitGapBound.rigid {H : PTm 2} (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) {A B : PTm 3}
    (ht : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (orbitMonomial V B p.E p.e S p.d q n (var 0)) p.d one ∈ theory M x)
    (i j : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (inst3 A i j (var 0) ≐ inst3 B i j (var 0)) ∈ theory M x := by
  let c := succ (inst2 H p.e (var 0))
  have eq := box_sum_scaleBox (M := M) (x := x) c
  have h : (boxSum (scaleBox c A) n q (var 0) ≐ boxSum (scaleBox c B) n q (var 0)) ∈
      theory M x := by
    ipra_derive [ht,a := eq A n q,d := eq B n q]
    exact ipra_chain [a,congrMul (.eqRefl c) ht,← d]
  have gaps := b t.identity_fixed.column h (by
    ipra_derive [ord := t.source,r := t.scale_eq c hp]
    ipra_alg_expr ord.andE₁.andE₁ with [r]
    rw [r,_root_.one_mul]) i j hi hj
  simp only [scaleBox_at,c] at gaps
  ipra_derive [u := le_of_scaled_gap gaps.1,w := le_of_scaled_gap gaps.2]
  exact le_antisymm u w

#print axioms OrbitGapBound.rigid

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
