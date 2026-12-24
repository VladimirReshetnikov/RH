import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCongruence

/-! # Comparing unit cosets by testing the ratio for subgroup membership -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def cosetTest (p : OrderProgram) (D : PTm 2) : PTm 3 :=
  let z : PTm 3 := var 2
  let E := inst1 p.E z
  let d := inst1 p.d z
  inst2 D (algMul E d (var 1) (unitInverse E (inst1 p.e z) d (var 0))) z

theorem cosetTest_at (p : OrderProgram) (D : PTm 2) (v w : PTm 1) :
    inst3 (cosetTest p D) v w (var 0) = read D (unitRatio p v w) := by
  change Syn.subst ![v,w,var 0] (cosetTest p D) = _
  simp only [cosetTest,TranslationTable.read,unitRatio,subst_inst2,subst_algMul,subst_unitInverse,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

def UnitMembership (M : PRAModel) (x : M.V) (p : OrderProgram) (U : PTm 1 → Prop)
    (D : PTm 2) : Prop :=
  ∀ {v}, UnitColumn M x p v → ((read D v ≐ zero) ∈ theory M x ↔ U v)

theorem UnitSubgroup.comparison {M : PRAModel} {x : M.V} {p : OrderProgram}
    {U : PTm 1 → Prop} {D : PTm 2} (h : UnitSubgroup M x p U)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (test : UnitMembership M x p U D) :
    UnitComparison M x p (UnitCoset M x p U) (cosetTest p D) := by
  intro v w a b
  rw [Matches,cosetTest_at]
  exact (test (a.ratio b ord).1).trans (h.coset_iff ord a b).symm

#print axioms cosetTest_at
#print axioms UnitSubgroup.comparison

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
