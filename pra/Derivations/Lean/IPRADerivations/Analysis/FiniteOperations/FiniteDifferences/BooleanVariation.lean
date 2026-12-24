import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.FamilyVariation

/-! # Variation of a decision made from a bounded family of tests

Any output bit can change by at most one, and only when some input
changes. This covers tie breaking and tests with a variable number
of arguments without expanding the decision into binary operations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation mem_or_iff)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {M : PRAModel} {x : M.V} {F : PTm 3} {C i : PTm 1}

theorem decision_change {a b : PTm 1}
    (ha : le a one ∈ theory M x) (hb : le b one ∈ theory M x)
    (stable : (∀ j, lt j C ∈ theory M x →
      (inst3 F i j (var 0) ≐ inst3 F (succ i) j (var 0)) ∈ theory M x) → (a ≐ b) ∈ theory M x) :
    le (absd a b) (inst2 (oB (changes F)) i (pairT C (var 0))) ∈ theory M x := by
  let s := ap2 (sumF (rowB (changes F))) C (pairT i (var 0))
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_eq_of_le (zero_le s))) with pos | eq
  · ipra_derive [ha,hb,pos]
    exact le_trans (absd_le (le_trans ha (le_add_left _ _)) (le_trans hb (le_add_left _ _)))
      (le_congr (.eqRefl _) (oB_at _ _ _ _).eqSymm pos)
  · have same := stable (by
      intro j hj
      ipra_derive [eq,hj]
      have h := (Fubini.row_pt (changes F) i j (var 0)).eqSymm.eqTrans
        (sum_zero_elim _ eq.eqSymm hj)
      rw [changes_at] at h
      exact le_antisymm (add_eq_zero_left h) (add_eq_zero_right h))
    ipra_derive [same]
    exact le_congr (coincide same).eqSymm (.eqRefl _) (zero_le _)

theorem boundedIndicator.of_tests {f : PTm 2} {N K : PTm 1}
    (bit : ∀ i, le i N ∈ theory M x → le (inst2 f i (var 0)) one ∈ theory M x)
    (tests : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB F) (pairT j (var 0))) N K)
    (stable : ∀ i, lt i N ∈ theory M x →
      (∀ j, lt j C ∈ theory M x →
        (inst3 F i j (var 0) ≐ inst3 F (succ i) j (var 0)) ∈ theory M x) →
      (inst2 f i (var 0) ≐ inst2 f (succ i) (var 0)) ∈ theory M x) :
    boundedIndicator M x f N (K*C) := by
  refine boundedIndicator.of_variation bit ?_
  let A := adB f (shiftBody f)
  have all := bounded M x (le (inst2 A (var 0) (Syn.shift (var 0 : PTm 1)))
    (inst2 (oB (changes F)) (var 0) (Syn.shift (pairT C (var 0))))) trivial N (by
      intro i hi
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      simp only [A,inst2_adB,inst2_shiftBody]
      have fit := ipra_fact [hi] => le_of_lt (a := i) hi
      exact decision_change (bit i fit) (bit (succ i) hi) (stable i hi))
  ipra_derive [all,bound := sum_over_tests tests]
  exact le_trans (sum_le_params _ _ _ _ _ all) bound

#print axioms decision_change
#print axioms boundedIndicator.of_tests

end LeanProofs.IPRA.Analysis.RowVariation
