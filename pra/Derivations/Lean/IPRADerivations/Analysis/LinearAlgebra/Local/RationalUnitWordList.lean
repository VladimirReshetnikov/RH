import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitWord
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Algebra.FiniteAlgebra.TranslationTable

/-! # A list of units covering all columns of bounded height -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalColumnHeight (height)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v H : PTm 1}

def unitWords (p : OrderProgram) (H : PTm 1) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  unitWord (up p.E) (up p.e) (up p.d) (up H) (var 0)

theorem unitWords_at (p : OrderProgram) (H i : PTm 1) :
    read (unitWords p H) i = unitWord p.E p.e p.d H i := by
  change Syn.subst ![i,var 0] (unitWords p H) = _
  simp only [unitWords,subst_unitWord,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem word_unit (ord : orderData p.E p.e p.d p.D ∈ theory M x) (H i : PTm 1) :
    UnitColumn M x p (read (unitWords p H) i) := by
  rw [unitWords_at]
  have inv := ipra_fact [ord] =>
    unit_word H i ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁
  refine ⟨ipra_fact [inv] => inv.andE₁,?_⟩
  ipra_derive [ord,inv]
  exact norm_of_inverse ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ inv

theorem UnitColumn.word (a : UnitColumn M x p v) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (h : le (height v p.d) H ∈ theory M x) :
    ∃ i, lt i (RationalColumnSearch.count p.d H) ∈ theory M x ∧
      matEq (read (unitWords p H) i) v p.d one ∈ theory M x := by
  refine ⟨RationalColumnSearch.index v p.d H,?_⟩
  rw [unitWords_at,← mem_and_iff]
  ipra_derive [ord,iv := a.integral,hv := a.unit,h]
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  exact word_of_inverse ord.andE₁.andE₁.andE₁ base ie (inverse_of_norm base ie iv hv) h

#print axioms unitWords_at
#print axioms word_unit
#print axioms UnitColumn.word

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
