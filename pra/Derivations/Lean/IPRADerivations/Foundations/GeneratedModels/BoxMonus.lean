import IPRADerivations.Core.LinearCombination
import IPRADerivations.Foundations.GeneratedModels.BoxSumLinearity
import IPRADerivations.Foundations.GeneratedModels.BoxSumRows

/-! # Positive and negative parts of a difference of rectangular arrays

When the arrays have equal totals, the two parts have equal totals as well. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V}

theorem inst3_monus {n : ℕ} (A B : PTm 3) (i j z : PTm n) :
    inst3 (monus A B) i j z = monus (inst3 A i j z) (inst3 B i j z) := by
  simp only [inst3,PTm.subst_monus]

theorem box_monus_at (A B : PTm 3) (i j z : PTm 1) :
    (inst3 (monus A B + B) i j z ≐ inst3 (monus B A + A) i j z) ∈ theory M x := by
  simp only [inst3,PTm.subst_add,PTm.subst_monus]
  exact of_derivation .nil (monus_max _ _)

theorem box_monus_eq {A B : PTm 3} {n q z : PTm 1}
    (h : (boxSum A n q z ≐ boxSum B n q z) ∈ theory M x) :
    (boxSum (monus A B) n q z ≐ boxSum (monus B A) n q z) ∈ theory M x := by
  have split (C D : PTm 3) :
      (boxSum (C+D) n q z ≐ boxSum C n q z + boxSum D n q z) ∈ theory M x := by
    apply box_sum_add
    intro i j _ _
    simp only [inst3,PTm.subst_add]
    exact of_derivation .nil (.eqRefl _)
  have eq := box_sum_eq (M := M) (x := x) (k := n) (q := q)
    (fun i j _ _ => box_monus_at A B i j z)
  ipra_derive [eq,left := split (monus A B) B,right := split (monus B A) A,h]
  ipra_lc natEq eq - natEq left + natEq right + natEq h

#print axioms inst3_monus
#print axioms box_monus_at
#print axioms box_monus_eq

end LeanProofs.IPRA.Foundations.GeneratedModels
