import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCorrectionReaders
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit

/-! # Lifting a kernel row to a unit with trivial orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n i : PTm 1}
variable {R : TranslationTable} {F G π Z K : PTm 2}

theorem UnitProjection.correct_row (d : UnitProjection M x p S n R F G π Z)
    (t : PeriodicAction M x p S n) (k : KernelNormLift M x p S n R π K)
    (hi : lt i R.size ∈ theory M x) (hf : (read F i ≐ R.e) ∈ theory M x) :
    let v := read (correctedRow p S n K Z) i
    UnitColumn M x p v ∧ (read π v ≐ i) ∈ theory M x ∧ UnitLink M x p S n p.e p.e v := by
  obtain ⟨z,eq⟩ := d.lift hi
  have a := t.identity_fixed
  have h : (R.mul (read π p.e) (read F (read π (read Z i))) ≐ read π p.e) ∈ theory M x := by
    ipra_derive [eq,hf,u := d.group.right (d.into a.column)]
    have e := (congrInst2 F eq (.eqRefl (var 0))).eqTrans hf
    exact (congrInst3 R.op (.eqRefl (read π p.e)) e (.eqRefl (var 0))).eqTrans u
  obtain ⟨v,proj,link⟩ := d.correct t k a a z h
  dsimp only
  rw [correctedRow_at]
  exact ⟨v,ipra_fact [proj,eq] => proj.eqTrans eq,link⟩

#print axioms UnitProjection.correct_row

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
