import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitQuotient

/-! # Lift the quotient rows and compare their number to the tag count -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (Shifts coset_row)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B : PTm 1}
variable {R : TranslationTable} {F G H J π U V : PTm 2}

theorem UnitQuotient.representatives (d : UnitQuotient M x p S n R F G H π U V B) :
    UnitRepresentatives M x p S n (R.cosetCount F G R.size)
      (pullTag V (R.cosetRows F G R.size)) := by
  constructor
  · intro a ha
    rw [pullTag_at]
    exact d.lift (coset_row ha).1 (coset_row ha).2
  intro a b ha hb rel
  rw [pullTag_at,pullTag_at] at rel
  obtain ⟨i,e⟩ := coset_row ha
  obtain ⟨j,f⟩ := coset_row hb
  have r := d.project i j e f rel
  exact ipra_fact [eq := (d.difference.image d.group).row_unique d.group hb ha r] => eq.eqSymm

theorem UnitQuotient.ratio (d : UnitQuotient M x p S n R F G H π U V B)
    (s : Shifts M x R F G H J B n) :
    le (n * R.cosetCount G H B) (R.cosetCount F G R.size) ∈ theory M x :=
  s.index_bound d.group d.product d.subgroup d.difference d.zero

#print axioms UnitQuotient.representatives
#print axioms UnitQuotient.ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
