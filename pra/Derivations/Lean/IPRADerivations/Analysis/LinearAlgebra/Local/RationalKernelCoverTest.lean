import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumnsTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProgram
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration

/-! # Comparing two active kernels over a common prime

A zero result means that the first address covers the second.
The test ignores every address whose flag differs from one. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

def active (M : PRAModel) (x : M.V) (f : PTm 2) (i : PTm 1) :=
  (inst2 f i (var 0) ≐ one) ∈ theory M x

def scan (b : ClassTable) (f : PTm 2) : PTm 3 :=
  let a (t : PTm 3) := monus one (eqb (inst2 f t (var 2)) one)
  let m (t : PTm 3) := inst2 b.m t (var 2)
  let T (t : PTm 3) := inst2 b.T t (var 2)
  let test := kernelLeBit (inst1 b.E (var 2)) (inst1 b.d (var 2)) (m (var 1)) (T (var 1)) (T (var 0))
  a (var 0) + (a (var 1) + (monus one (eqb (m (var 1)) (m (var 0))) + monus one (eqb test one)))

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f : PTm 2} {N i j : PTm 1}

private theorem check_iff {a c u : PTm 1} :
    (monus one (eqb a c) + u ≐ zero) ∈ theory M x ↔
      (a ≐ c) ∈ theory M x ∧ (u ≐ zero) ∈ theory M x := by
  constructor
  · intro h
    exact ⟨ipra_fact [h] => Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left h),
      ipra_fact [h] => Common.add_eq_zero_right h⟩
  · rintro ⟨e,h⟩
    ipra_derive [e,h]
    exact (congrAdd (Common.eqb_compl_zero_of_eq e) h).eqTrans (add_zero zero)

theorem scan_iff :
    Matches M x (b.scan f) (var 0) i j ↔ active M x f i ∧ active M x f j ∧
      (b.modulus j ≐ b.modulus i) ∈ theory M x ∧
      (kernelLeBit b.E b.d (b.modulus j) (b.left j) (b.left i) ≐ one) ∈ theory M x := by
  simp only [Matches,inst3,scan,PTm.subst_add,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero,subst_eqb,subst_kernelLeBit,
    subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]
  rw [check_iff,check_iff,check_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => ipra_fact [h] => Common.eq_of_eqb_compl_zero h,
    fun h => ipra_fact [h] => Common.eqb_compl_zero_of_eq h⟩

#print axioms scan_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
