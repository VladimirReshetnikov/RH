import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelPrograms

/-! # A finite multiplicative congruence with unit representatives -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z : PTm 2}

/-- Equality of labels is a multiplicative congruence on units.
Every label in the interval has a chosen representative. -/
structure UnitLabels (M : PRAModel) (x : M.V) (p : OrderProgram) (L : PTm 1)
    (π Z : PTm 2) : Prop where
  into : ∀ {v}, UnitColumn M x p v → lt (read π v) L ∈ theory M x
  congr : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    matEq v w p.d one ∈ theory M x → (read π v ≐ read π w) ∈ theory M x
  mul : ∀ {v v' w w'}, UnitColumn M x p v → UnitColumn M x p v' →
    UnitColumn M x p w → UnitColumn M x p w' →
    (read π v ≐ read π v') ∈ theory M x → (read π w ≐ read π w') ∈ theory M x →
    (read π (algMul p.E p.d v w) ≐ read π (algMul p.E p.d v' w')) ∈ theory M x
  lift : ∀ {i}, lt i L ∈ theory M x →
    UnitColumn M x p (read Z i) ∧ (read π (read Z i) ≐ i) ∈ theory M x

def StableLabels (M : PRAModel) (x : M.V) (p : OrderProgram) (S : PTm 1) (π : PTm 2) : Prop :=
  ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w → (read π v ≐ read π w) ∈ theory M x →
    (read π (matMul S v p.d p.d one) ≐ read π (matMul S w p.d p.d one)) ∈ theory M x

theorem UnitLabels.map (d : UnitLabels M x p L π Z)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) :
    (read π (algMul p.E p.d v w) ≐ (unitTable p L π Z).mul (read π v) (read π w)) ∈
      theory M x := by
  obtain ⟨a',e⟩ := d.lift (d.into a)
  obtain ⟨b',f⟩ := d.lift (d.into b)
  rw [unitTable_at]
  exact d.mul a a' b b' (ipra_fact [e] => e.eqSymm) (ipra_fact [f] => f.eqSymm)

theorem UnitLabels.map_at (d : UnitLabels M x p L π Z)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (e : (read π v ≐ i) ∈ theory M x) (f : (read π w ≐ j) ∈ theory M x) :
    (read π (algMul p.E p.d v w) ≐ (unitTable p L π Z).mul i j) ∈ theory M x := by
  ipra_derive [m := d.map a b,e,f]
  exact m.eqTrans (congrInst3 (unitTable p L π Z).op e f (.eqRefl (var 0)))

#print axioms UnitLabels.map
#print axioms UnitLabels.map_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
