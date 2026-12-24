import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumnAction
import IPRADerivations.Algebra.FiniteAlgebra.TranslationCosets

/-! # Project fixed units and orbit products to the kernel of the difference map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct)
open RationalMatrixAlgebra (matMul matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z : PTm 2}

/-- A finite multiplicative image of the units with chosen preimages.
The maps F and G record the orbit product and the quotient S(v)/v. -/
structure UnitProjection (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n : PTm 1) (R : TranslationTable) (F G π Z : PTm 2) : Prop where
  group : R.Group M x
  product : R.Hom M x F
  difference : R.Hom M x G
  into : ∀ {v}, UnitColumn M x p v → lt (read π v) R.size ∈ theory M x
  congr : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    matEq v w p.d one ∈ theory M x → (read π v ≐ read π w) ∈ theory M x
  map : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    (read π (algMul p.E p.d v w) ≐ R.mul (read π v) (read π w)) ∈ theory M x
  change : ∀ {v}, UnitColumn M x p v →
    (R.mul (read G (read π v)) (read π v) ≐ read π (matMul S v p.d p.d one)) ∈ theory M x
  orbit : ∀ {v}, UnitColumn M x p v →
    (read F (read π v) ≐ read π (orbitProduct p.E p.e S p.d v n)) ∈ theory M x
  lift : ∀ {i}, lt i R.size ∈ theory M x →
    UnitColumn M x p (read Z i) ∧ (read π (read Z i) ≐ i) ∈ theory M x

theorem UnitProjection.fixed (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (a : FixedUnit M x p S v) :
    lt (read π v) R.size ∈ theory M x ∧ (read G (read π v) ≐ R.e) ∈ theory M x := by
  have i := d.into a.column
  have eq := d.congr (a.column.action t) a.column a.fixed
  refine ⟨i,d.group.cancel (d.difference.into i) d.group.identity i ?_⟩
  ipra_derive [h := d.change a.column,eq,left := d.group.left i]
  exact h.eqTrans (eq.eqTrans left.eqSymm)

theorem UnitProjection.zero (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (hi : lt i R.size ∈ theory M x) : (read G (read F i) ≐ R.e) ∈ theory M x := by
  obtain ⟨a,e⟩ := d.lift hi
  ipra_derive [eq := (d.fixed t (a.orbit t)).2,u := d.orbit a,e]
  have h := (congrInst2 F e.eqSymm (.eqRefl (var 0))).eqTrans u
  exact (congrInst2 G h (.eqRefl (var 0))).eqTrans eq

#print axioms UnitProjection.fixed
#print axioms UnitProjection.zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
