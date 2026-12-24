import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BooleanVariation

/-! # Decisions depending on two tests at each coordinate

Charge a change to the second family if it changes, and otherwise
to the first. Tests shared by many clauses are counted only once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {M : PRAModel} {x : M.V} {F G : PTm 3} {C i : PTm 1}

def unchanged (M : PRAModel) (x : M.V) (F : PTm 3) (i C : PTm 1) : Prop :=
  ∀ j, lt j C ∈ theory M x →
    (inst3 F i j (var 0) ≐ inst3 F (succ i) j (var 0)) ∈ theory M x

private theorem paired_change {a b : PTm 1}
    (ha : le a one ∈ theory M x) (hb : le b one ∈ theory M x)
    (stable : unchanged M x F i C → unchanged M x G i C → (a ≐ b) ∈ theory M x) :
    le (absd a b) (inst2 (oB (changes F)) i (pairT C (var 0)) +
      inst2 (oB (changes G)) i (pairT C (var 0))) ∈ theory M x := by
  by_cases e : unchanged M x G i C
  · have h := decision_change (F := F) (i := i) (C := C) ha hb (fun s => stable s e)
    ipra_derive [h]
    exact le_trans h (le_add_right _ _)
  · have h := decision_change (F := G) (i := i) (C := C) ha hb (fun s => (e s).elim)
    ipra_derive [h]
    exact le_trans h (le_add_left _ _)

theorem boundedIndicator.of_paired_tests {f : PTm 2} {N K J : PTm 1}
    (bit : ∀ i, le i N ∈ theory M x → le (inst2 f i (var 0)) one ∈ theory M x)
    (left : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB F) (pairT j (var 0))) N K)
    (right : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB G) (pairT j (var 0))) N J)
    (stable : ∀ i, lt i N ∈ theory M x → unchanged M x F i C → unchanged M x G i C →
      (inst2 f i (var 0) ≐ inst2 f (succ i) (var 0)) ∈ theory M x) :
    boundedIndicator M x f N ((K+J)*C) := by
  refine boundedIndicator.of_variation bit ?_
  let A := adB f (shiftBody f)
  let B := addBody (oB (changes F)) (oB (changes G))
  have all := bounded M x (le (inst2 A (var 0) (Syn.shift (var 0 : PTm 1)))
    (inst2 B (var 0) (Syn.shift (pairT C (var 0))))) trivial N (by
      intro i hi
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      simp only [A,B,inst2_adB,inst2_shiftBody,inst2_addBody]
      have fit := ipra_fact [hi] => le_of_lt (a := i) hi
      exact paired_change (bit i fit) (bit (succ i) hi) (stable i hi))
  ipra_derive [all,u := sum_over_tests left,v := sum_over_tests right]
  exact le_trans (sum_le_params _ _ _ _ _ all)
    (le_congr (sum_add _ _ _ _).eqSymm (add_mul _ _ _).eqSymm (add_le_add₂ u v))

#print axioms boundedIndicator.of_paired_tests

end LeanProofs.IPRA.Analysis.RowVariation
