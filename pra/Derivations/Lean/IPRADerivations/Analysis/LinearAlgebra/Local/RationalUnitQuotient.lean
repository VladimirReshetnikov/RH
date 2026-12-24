import IPRADerivations.Algebra.FiniteAlgebra.TranslationIndex
import IPRADerivations.Algebra.FiniteAlgebra.TranslationLabelEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSeparatedUnitChoices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagPullback

/-! # Pull fixed-unit tags back from a finite quotient -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read Related Subgroup)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B : PTm 1}
variable {R : TranslationTable} {F G H J π U V : PTm 2}

/-- Arithmetic data for a finite quotient of the units. F records the
orbit product, G the change of generator, and H the translations used
to compare fixed units. U lifts a comparison and V lifts a kernel row. -/
structure UnitQuotient (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n : PTm 1) (R : TranslationTable) (F G H π U V : PTm 2) (B : PTm 1) : Prop where
  group : R.Group M x
  product : TranslationTable.Hom M x R F
  difference : TranslationTable.Hom M x R G
  zero : ∀ {i}, lt i R.size ∈ theory M x → (read G (read F i) ≐ R.e) ∈ theory M x
  subgroup : Subgroup M x R H B
  fixed : ∀ {η}, FixedUnit M x p S η → lt (read π η) R.size ∈ theory M x ∧
    (read G (read π η) ≐ R.e) ∈ theory M x
  link : ∀ {η θ}, FixedUnit M x p S η → FixedUnit M x p S θ →
    Related M x R H B (read π η) (read π θ) →
    UnitLink M x p S n η θ (read U (pairT η θ))
  lift : ∀ {i}, lt i R.size ∈ theory M x → (read F i ≐ R.e) ∈ theory M x →
    UnitLink M x p S n p.e p.e (read V i)
  project : ∀ {i j}, lt i R.size ∈ theory M x → lt j R.size ∈ theory M x →
    (read F i ≐ R.e) ∈ theory M x → (read F j ≐ R.e) ∈ theory M x →
    UnitRelated M x p S (read V i) (read V j) → Related M x R G R.size j i

theorem UnitQuotient.tags (d : UnitQuotient M x p S n R F G H π U V B) :
    UnitTags M x p S n (R.cosetCount G H B) (pullTag (R.cosetLabels G H B) π) U := by
  constructor
  · intro η h
    rw [pullTag_at]
    obtain ⟨i,e⟩ := d.fixed h
    exact (d.subgroup.label_spec d.group i e).1
  intro η θ h z eq
  rw [pullTag_at,pullTag_at] at eq
  obtain ⟨i,e⟩ := d.fixed h
  obtain ⟨j,f⟩ := d.fixed z
  exact d.link h z (d.subgroup.related_of_label d.group i j e f eq)

#print axioms UnitQuotient.tags

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
