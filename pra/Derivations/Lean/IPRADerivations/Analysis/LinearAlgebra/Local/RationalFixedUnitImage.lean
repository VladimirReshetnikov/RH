import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitRatio

/-! # Projected fixed units contain the norm image and are closed under division -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

def FixedImage (M : PRAModel) (x : M.V) (p : OrderProgram) (S : PTm 1) (π : PTm 2)
    (i : PTm 1) : Prop :=
  ∃ v, FixedUnit M x p S v ∧ (read π v ≐ i) ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n i j k : PTm 1}
variable {R : TranslationTable} {F G π Z : PTm 2}

theorem UnitProjection.norm_image (d : UnitProjection M x p S n R F G π Z)
    (t : PeriodicAction M x p S n) (hi : lt i R.size ∈ theory M x) :
    FixedImage M x p S π (read F i) := by
  obtain ⟨v,eq⟩ := d.lift hi
  refine ⟨_,v.orbit t,?_⟩
  ipra_derive [h := d.orbit v,eq]
  exact h.eqSymm.eqTrans (congrInst2 F eq (.eqRefl (var 0)))

theorem FixedImage.mul (a : FixedImage M x p S π i) (b : FixedImage M x p S π j)
    (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n) :
    FixedImage M x p S π (R.mul i j) := by
  obtain ⟨v,u,ev⟩ := a
  obtain ⟨w,z,ew⟩ := b
  refine ⟨_,u.mul z t,?_⟩
  ipra_derive [m := d.map u.column z.column,ev,ew]
  exact m.eqTrans (congrInst3 R.op ev ew (.eqRefl (var 0)))

theorem FixedImage.factor (a : FixedImage M x p S π i) (b : FixedImage M x p S π j)
    (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (hk : lt k R.size ∈ theory M x) (eq : (R.mul k i ≐ j) ∈ theory M x) :
    FixedImage M x p S π k := by
  obtain ⟨v,u,ev⟩ := a
  obtain ⟨w,z,ew⟩ := b
  have r : FixedUnit M x p S (unitRatio p v w) := z.mul (u.inverse t) t
  have link : matEq (algMul p.E p.d (unitRatio p v w) v) w p.d one ∈ theory M x := by
    ipra_derive [ord := t.source,iv := u.integral,nv := u.unit]
    have inv := inverse_of_norm ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iv nv
    exact associate_cancel ord.andE₁.andE₁.andE₁ w (inverse_symm ord.andE₁.andE₁ inv)
  have prod := d.congr (r.column.mul u.column t.source) z.column link
  refine ⟨_,r,d.group.cancel (d.into r.column) hk (d.into u.column) ?_⟩
  ipra_derive [m := d.map r.column u.column,prod,ev,ew,eq]
  exact ipra_chain [← m,prod,ew,← eq,congrInst3 R.op (.eqRefl k) ev.eqSymm (.eqRefl (var 0))]

#print axioms UnitProjection.norm_image
#print axioms FixedImage.mul
#print axioms FixedImage.factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
