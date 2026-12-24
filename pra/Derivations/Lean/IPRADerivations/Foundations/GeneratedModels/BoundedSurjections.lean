import IPRADerivations.Foundations.GeneratedModels.ClassCover
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Counting an interval via the first row in each nonempty fiber -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open BoundedClasses (least subst_least least_match)
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {M N R i j : PTm 1}

private def fiberTest (f : PTm 2) : PTm 3 :=
  monus one (eqb (inst2 f (var 0) (var 2)) (var 1))

private theorem test_at (f : PTm 2) (i j : PTm 1) :
    inst3 (fiberTest f) i j (var 0) = monus one (eqb (inst2 f i (var 0)) j) := by
  change Syn.subst ![i,j,var 0] (fiberTest f) = _
  simp only [fiberTest,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero,
    subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

def firstInFiber (f : PTm 2) (M : PTm 1) : PTm 2 :=
  least (fiberTest f) (inst1 M (var 1)) (var 1) (var 0)

theorem firstInFiber_spec (f : PTm 2) (hi : lt i M ∈ theory D x)
    (hit : (inst2 f i (var 0) ≐ j) ∈ theory D x) :
    let l := inst2 (firstInFiber f M) j (var 0)
    lt l M ∈ theory D x ∧ (inst2 f l (var 0) ≐ j) ∈ theory D x := by
  have eq : inst2 (firstInFiber f M) j (var 0) = least (fiberTest f) M (var 0) j := by
    simp only [firstInFiber,inst2,subst_least,subst_inst1,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  simp only [eq]
  apply mem_and_iff.mp
  ipra_derive [hi,hit]
  have t := Common.eqb_compl_zero_of_eq hit
  rw [← test_at] at t
  have m := least_match hi t
  rw [test_at] at m
  exact .andI m.andE₁ (Common.eq_of_eqb_compl_zero m.andE₂)

theorem surjection_le (f : PTm 2)
    (onto : ∀ j, lt j N ∈ theory D x → ∃ i, lt i M ∈ theory D x ∧
      (inst2 f i (var 0) ≐ j) ∈ theory D x) :
    le N M ∈ theory D x := by
  have split (j : PTm 1) (hj : lt j N ∈ theory D x) :
      let i := inst2 (firstInFiber f M) j (var 0)
      lt i M ∈ theory D x ∧ (inst2 f i (var 0) ≐ j) ∈ theory D x := by
    obtain ⟨_,hi,hit⟩ := onto j hj
    exact firstInFiber_spec f hi hit
  refine injection_le (firstInFiber f M) (var 0) (fun j hj => (split j hj).1) ?_
  intro i j hi hj eq
  ipra_derive [eq,a := (split i hi).2,b := (split j hj).2]
  exact a.eqSymm.eqTrans ((congrInst2 f eq (.eqRefl _)).eqTrans b)

#print axioms firstInFiber_spec
#print axioms surjection_le

end LeanProofs.IPRA.Foundations.GeneratedModels
