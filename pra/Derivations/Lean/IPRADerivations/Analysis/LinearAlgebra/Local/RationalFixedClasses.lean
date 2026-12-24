import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNumber

/-! # Reading fixed ideal classes

Keep a fixed address and send every other address to the principal
class. A class endomorphism fixes the principal class, so this fallback
leaves the set of fixed values unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open RationalMatrixAlgebra (condVal subst_condVal condVal_one condVal_zero)

def OrderProgram.fixedReader (p : OrderProgram) (σ : PTm 2) : PTm 2 :=
  condVal (eqb (inst2 σ (var 0) (var 1)) (var 0)) (var 0) (inst1 p.principal (var 1))

abbrev OrderProgram.fixedCount (p : OrderProgram) (σ : PTm 2) :=
  (p.values (p.fixedReader σ)).card

theorem OrderProgram.fixedReader_at (p : OrderProgram) (σ : PTm 2) (a : PTm 1) :
    inst2 (p.fixedReader σ) a (var 0) =
      condVal (eqb (inst2 σ a (var 0)) a) a p.principal := by
  change Syn.subst ![a,var 0] (p.fixedReader σ) = _
  simp only [fixedReader,subst_condVal,subst_eqb,subst_inst2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {σ : PTm 2} {k a : PTm 1}

theorem OrderProgram.fixedReader_of_eq (p : OrderProgram)
    (fix : (inst2 σ a (var 0) ≐ a) ∈ theory M x) :
    (inst2 (p.fixedReader σ) a (var 0) ≐ a) ∈ theory M x := by
  rw [fixedReader_at]
  ipra_derive [fix]
  exact condVal_one (eqb_of_eq fix)

theorem ClassHom.fixedReader_spec (s : ClassHom M x p p k k σ) (ha : p.Active M x a) :
    p.Active M x (inst2 (p.fixedReader σ) a (var 0)) ∧
    (inst2 σ (inst2 (p.fixedReader σ) a (var 0)) (var 0) ≐
      inst2 (p.fixedReader σ) a (var 0)) ∈ theory M x := by
  let y := inst2 (p.fixedReader σ) a (var 0)
  have transfer {b : PTm 1} (hb : p.Active M x b) (fixed : (inst2 σ b (var 0) ≐ b) ∈ theory M x)
      (eq : (y ≐ b) ∈ theory M x) :
      p.Active M x y ∧ (inst2 σ y (var 0) ≐ y) ∈ theory M x := by
    constructor
    · ipra_derive [hb,eq]
      ipra_rw [← eq] at hb using [subst_classBit]
      exact hb
    · ipra_derive [eq,fixed]
      exact ipra_chain [congrInst2 σ eq (.eqRefl (var 0)),fixed,← eq]
  by_cases fix : (inst2 σ a (var 0) ≐ a) ∈ theory M x
  · exact transfer ha fix (p.fixedReader_of_eq fix)
  · refine transfer (ClassImage.principal_live (b := p.classes) s.source) s.unit ?_
    dsimp only [y]
    rw [OrderProgram.fixedReader_at]
    ipra_derive [off := mem_neg_iff.mpr fix]
    exact condVal_zero (eqb_of_ne off)

#print axioms OrderProgram.fixedReader_at
#print axioms OrderProgram.fixedReader_of_eq
#print axioms ClassHom.fixedReader_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
