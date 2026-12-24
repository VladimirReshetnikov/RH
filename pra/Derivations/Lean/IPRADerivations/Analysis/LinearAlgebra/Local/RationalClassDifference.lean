import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDivisionReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism

/-! # The class difference of an endomorphism

At an active address a the difference is the quotient σ(a) / a. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def OrderProgram.difference (p : OrderProgram) (k : PTm 1) (σ : PTm 2) : PTm 2 :=
  let up (z : PTm 1) := inst1 z (var 1)
  classDivide (up p.E) (up p.e) (up p.d) (up p.D) (up k) (var 0) σ

theorem OrderProgram.difference_at (p : OrderProgram) (k : PTm 1) (σ : PTm 2) (a : PTm 1) :
    inst2 (p.difference k σ) a (var 0) =
      classDivide p.E p.e p.d p.D k a (inst2 σ a (var 0)) := by
  simp only [inst2,difference,subst_classDivide,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k a : PTm 1} {σ : PTm 2}

theorem ClassHom.difference_spec (s : ClassHom M x p p k k σ) (ha : p.Active M x a) :
    p.Active M x (inst2 (p.difference k σ) a (var 0)) ∧
      (p.times k a (inst2 (p.difference k σ) a (var 0)) ≐ inst2 σ a (var 0)) ∈ theory M x := by
  rw [OrderProgram.difference_at]
  exact s.dom.divide_spec s.source ha (s.active ha)

#print axioms OrderProgram.difference_at
#print axioms ClassHom.difference_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
