import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection
import IPRADerivations.Foundations.GuardedTotalization

/-! # Selecting terms within an initial segment

The test is zero precisely when the index lies below the cutoff and
the selector returns zero. The selector copies the chosen code unchanged.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory mem_neg_iff)
open ModelCompleteness (PRAModel)
open GuardedTotalization (sel sel_one sel_zero)

def chooseFactor (N : PTm 1) (W f g : PTm 2) : PTm 2 :=
  sel (eqb (monus (succ (var 0)) (inst1 N (var 1)) + W) zero) f g

variable {M : PRAModel} {x : M.V} {N i : PTm 1} {W f g : PTm 2}

private theorem choose_at :
    inst2 (chooseFactor N W f g) i (var 0) =
      sel (eqb (monus (succ i) N + inst2 W i (var 0)) zero)
        (inst2 f i (var 0)) (inst2 g i (var 0)) := by
  simp only [inst2, chooseFactor, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_eqb, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    subst_inst1, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

private theorem enabled_iff :
    (monus (succ i) N + inst2 W i (var 0) ≐ zero) ∈ theory M x ↔
      lt i N ∈ theory M x ∧ selected M x W i (var 0) := by
  unfold selected
  constructor
  · intro h
    exact ⟨ipra_fact [h] => add_eq_zero_left h, ipra_fact [h] => add_eq_zero_right h⟩
  · rintro ⟨hi, hw⟩
    unfold lt le at hi
    ipra_derive [hi, hw]
    exact (congrAdd hi hw).eqTrans (zero_add _)

theorem choose_yes (hi : lt i N ∈ theory M x) (hw : selected M x W i (var 0)) :
    (inst2 (chooseFactor N W f g) i (var 0) ≐ inst2 f i (var 0)) ∈ theory M x := by
  rw [choose_at]
  ipra_derive [hit := enabled_iff.mpr ⟨hi, hw⟩]
  exact sel_one (eqb_of_eq hit)

theorem choose_no (h : ¬ (lt i N ∈ theory M x ∧ selected M x W i (var 0))) :
    (inst2 (chooseFactor N W f g) i (var 0) ≐ inst2 g i (var 0)) ∈ theory M x := by
  rw [choose_at]
  ipra_derive [miss := mem_neg_iff.mpr (mt enabled_iff.mp h)]
  exact sel_zero (eqb_of_ne miss)

#print axioms choose_yes
#print axioms choose_no

end LeanProofs.IPRA.Foundations.WeightedSelection
