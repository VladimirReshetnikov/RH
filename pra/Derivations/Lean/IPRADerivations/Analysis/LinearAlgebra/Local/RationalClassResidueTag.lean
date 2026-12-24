import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagCongruence

/-! # The residue tag on ideal classes respects multiplication -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def classResidueTag (E e d D k : PTm 1) (F : PTm 2) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  inst2 F (classCofactor (up E) (up e) (up d) (up D) (up k) (var 0)) (var 1)

theorem classResidueTag_at (E e d D k : PTm 1) (F : PTm 2) (i : PTm 1) :
    inst2 (classResidueTag E e d D k F) i (var 0) =
      inst2 F (classCofactor E e d D k i) (var 0) := by
  change Syn.subst ![i,var 0] (classResidueTag E e d D k F) = _
  simp only [classResidueTag,subst_inst2,subst_classCofactor,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {E e d D k r i j : PTm 1} {F : PTm 2}

theorem NormTag.congruence (t : NormTag M x E d r F) (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hr : dvd r k ∈ theory M x) :
    ClassImage.TagCongruence M x E e d D k (classResidueTag E e d D k F) := by
  intro a u v ha hu hv eq
  rw [classResidueTag_at,classResidueTag_at] at eq ⊢
  have m := (t.mul_iff (h.coprime ord hu hr).1 (h.coprime ord hv hr).1
    (h.coprime ord ha hr).1).mpr eq
  ipra_derive [m,f := t.product h ord hr ha hu,g := t.product h ord hr ha hv]
  exact ipra_chain [f,congrInst2 F (mul_comm _ _) (.eqRefl _),m,
    congrInst2 F (mul_comm _ _) (.eqRefl _),← g]

#print axioms classResidueTag_at
#print axioms NormTag.congruence

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
