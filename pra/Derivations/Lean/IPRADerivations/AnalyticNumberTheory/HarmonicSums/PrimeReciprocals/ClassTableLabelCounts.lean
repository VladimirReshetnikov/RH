import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMask
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelThresholdComparison
import IPRADerivations.Core.ShiftInstantiation

/-! # Reading the multiplicity of an output label

Keep the input label as a parameter of the rank computation so it can
vary under bounded induction. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (labelColumn)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)

private def labelMask (E e d D : PTm 1) (act : PTm 3) (i : PTm 1) : PTm 3 :=
  let up (t : PTm 1) := inst1 t (var 2)
  classBit (up E) (up e) (up d) (up D) (var 0) * eqb act (up i)

def labelCount (E e d D : PTm 1) (act : PTm 3) (i : PTm 1) : PTm 2 :=
  rank (colB (labelMask E e d D act i)) (inst1 (classLimit d D) (var 1))
    (pairT (var 0) (var 1))

private theorem labelMask_at (E e d D : PTm 1) (act : PTm 3) (i j : PTm 1) (a : PTm 2) :
    inst3 (labelMask E e d D act i) a (Syn.shift j) (var 1) =
      inst2 (ClassMask.mk E e d D (labelColumn act j) i).keep a (var 1) := by
  rw [inst3,inst2]
  simp only [labelMask,keep,labelColumn,PTm.subst_mul,subst_classBit,subst_eqb,
    subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [Instantiation.substitute_slot j]
  rfl

theorem labelCount_at {Γ : List (Fm PTm 1)} (E e d D : PTm 1) (act : PTm 3) (i j : PTm 1) :
    Γ ⊢[PRAAx] inst2 (labelCount E e d D act i) j (var 0) ≐
      (ClassMask.mk E e d D (labelColumn act j) i).count := by
  rw [inst2]
  simp only [labelCount,rank,subst_ap2,subst_inst1,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ha]
  rw [inst2_sgB,inst2_sgB]
  refine Common.congrSg ((Fubini.col_pt (labelMask E e d D act i) (var 0) (Syn.shift j)
    (var 1)).eqTrans ?_)
  rw [labelMask_at]
  exact .eqRefl _

#print axioms labelCount_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
