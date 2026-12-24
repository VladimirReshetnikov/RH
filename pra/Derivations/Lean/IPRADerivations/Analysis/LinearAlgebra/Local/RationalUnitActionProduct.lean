import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumnAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceBit
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Products of units interleaved with a periodic action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open RationalCyclicProduct (actionProduct subst_actionProduct actionProduct_zero actionProduct_succ)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integerRectB formula_integerRectB)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {A : PTm 2} {S n z k : PTm 1}

private theorem bounded_unit (E d V : PTm 2) :
    BoundedTest (integerRect V d one ⋏ (norm E d V ≐ one)) := by
  refine ⟨.and (integerRectB V d one) (.eq (norm E d V) one),fun _ _ => ?_⟩
  simp only [formula,formula_integerRectB]

theorem UnitColumn.of_code {v w : PTm 1} (a : UnitColumn M x p v)
    (e : (w ≐ v) ∈ theory M x) : UnitColumn M x p w := by
  constructor
  · ipra_derive [e,h := a.integral]
    ipra_rw [e] using [subst_integerRect]
    exact h
  · ipra_derive [e,h := a.unit]
    ipra_rw [e] using [subst_norm]
    exact h

theorem PeriodicAction.unit_product (t : PeriodicAction M x p S n)
    (rows : ∀ i, lt i k ∈ theory M x → UnitColumn M x p (inst2 A i z)) :
    UnitColumn M x p (actionProduct A p.E p.e S p.d z k) := by
  let V := actionProduct A (Syn.shift p.E) (Syn.shift p.e) (Syn.shift S)
    (Syn.shift p.d) (Syn.shift z) (var 0)
  refine bounded_induction (M := M) (x := x)
    (P := fun i => UnitColumn M x p (actionProduct A p.E p.e S p.d z i))
    k (bounded_unit (Syn.shift p.E) (Syn.shift p.d) V) ?_ ?_ ?_
  · intro i
    simp only [V,Fm.subst_and,Fm.subst_eq,subst_integerRect,subst_norm,subst_actionProduct,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,InductTactics.subst_one,mem_and_iff]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.integral,h.unit⟩⟩
  · apply UnitColumn.of_code t.identity_fixed.column
    ipra_derive []
    exact actionProduct_zero _ _ _ _ _ _
  · intro i hi ih
    apply UnitColumn.of_code ((rows i hi).mul (ih.action t) t.source)
    ipra_derive []
    exact actionProduct_succ _ _ _ _ _ _ _

#print axioms UnitColumn.of_code
#print axioms PeriodicAction.unit_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
