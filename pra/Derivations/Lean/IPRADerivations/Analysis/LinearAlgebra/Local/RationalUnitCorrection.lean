import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitRatio
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedOrbit

/-! # Correct an orbit equation without changing the projected unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B η θ v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

/-- Only fixed units in the kernel need a norm lift in that kernel. -/
def KernelNormLift (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n : PTm 1) (R : TranslationTable) (π K : PTm 2) : Prop :=
  ∀ {v}, FixedUnit M x p S v → (read π v ≐ R.e) ∈ theory M x →
    let a := read K v
    UnitColumn M x p a ∧ (read π a ≐ R.e) ∈ theory M x ∧
      matEq (orbitProduct p.E p.e S p.d a n) v p.d one ∈ theory M x

def correctedUnit (p : OrderProgram) (S n : PTm 1) (K : PTm 2) (η θ z : PTm 1) :=
  let r := algMul p.E p.d η (orbitProduct p.E p.e S p.d z n)
  algMul p.E p.d z (read K (unitRatio p r θ))

theorem UnitProjection.correct (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (k : KernelNormLift M x p S n R π K)
    (a : FixedUnit M x p S η) (b : FixedUnit M x p S θ) (z : UnitColumn M x p v)
    (eq : (R.mul (read π η) (read F (read π v)) ≐ read π θ) ∈ theory M x) :
    let w := correctedUnit p S n K η θ v
    UnitColumn M x p w ∧ (read π w ≐ read π v) ∈ theory M x ∧ UnitLink M x p S n η θ w := by
  have q := z.orbit t
  have e : (read π (algMul p.E p.d η (orbitProduct p.E p.e S p.d v n)) ≐ read π θ) ∈ theory M x := by
    ipra_derive [m := d.map a.column q.column,h := d.orbit z,eq]
    exact m.eqTrans ((congrInst3 R.op (.eqRefl _) h.eqSymm (.eqRefl (var 0))).eqTrans eq)
  obtain ⟨δ,h,link⟩ := d.ratio t (a.mul q t) b e
  obtain ⟨u,oneU,normU⟩ := k δ h
  have w := z.mul u t.source
  refine ⟨w,?_,w.integral,w.live t.source,?_⟩
  · ipra_derive [m := d.map z u,oneU,id := d.group.right (d.into z)]
    exact m.eqTrans ((congrInst3 R.op (.eqRefl _) oneU (.eqRefl (var 0))).eqTrans id)
  · let r := unitRatio p (algMul p.E p.d η (orbitProduct p.E p.e S p.d v n)) θ
    ipra_derive [ord := t.source,act := t.action,normU,link]
    have c := ord.andE₁.andE₁
    have m := RationalCyclicProduct.orbitProduct_mul n v (read K r) c act
    unfold correctedUnit
    ipra_alg_expr c with [m,normU,link]
    rw [← m,normU,← link]
    ring

#print axioms UnitProjection.correct

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
