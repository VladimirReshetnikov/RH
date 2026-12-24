import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices

/-! # Project changes of generator to finite coset relations -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
  (read Related)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z : PTm 2}

/-- A change of generator descends to a translate by the finite difference map. -/
theorem UnitProjection.relation (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (iv : (read π v ≐ i) ∈ theory M x) (jw : (read π w ≐ j) ∈ theory M x)
    (r : UnitRelated M x p S v w) : Related M x R G R.size j i := by
  obtain ⟨z,iz,nz,eq⟩ := r
  have u : UnitColumn M x p z := ⟨iz,nz⟩
  have act := u.action t
  have rel := d.congr (b.mul act t.source) (a.mul u t.source) eq
  have hu := d.into u
  have hg := d.difference.into hu
  refine ⟨read π z,hu,?_⟩
  have h : (R.mul (read π w) (read G (read π z)) ≐ read π v) ∈ theory M x := by
    apply d.group.cancel (d.group.closed (d.into b) hg) (d.into a) hu
    ipra_derive [step := d.group.assoc (d.into b) hg hu,chg := d.change u,
      left := d.map b act,rel,right := d.map a u]
    exact ipra_chain [step,congrInst3 R.op (.eqRefl _) chg (.eqRefl (var 0)),← left,rel,right]
  ipra_derive [h,iv,jw]
  exact (congrInst3 R.op jw.eqSymm (.eqRefl _) (.eqRefl (var 0))).eqTrans (h.eqTrans iv)

#print axioms UnitProjection.relation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
