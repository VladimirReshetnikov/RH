import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.VariationAllowance
import IPRADerivations.Core.Fubini

/-! # Summing changes in a variable family of tests

The first input is the position, the second the test index. Apply
finite Fubini to the absolute changes. This uses each test's bound
separately, without requiring a uniform program for its witness. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {n : ℕ} {Γ : List (Fm PTm n)}

def changes (F : PTm 3) : PTm 3 :=
  absd F (inst3 F (succ (var 0)) (var 1) (var 2))

theorem changes_at (F : PTm 3) (i j y : PTm n) :
    inst3 (changes F) i j y = absd (inst3 F i j y) (inst3 F (succ i) j y) := by
  unfold changes absd Common.ad
  rw [inst3,PTm.subst_add,PTm.subst_monus,PTm.subst_monus,subst_inst3]
  rfl

theorem column_variation (F : PTm 3) (j N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (changes F)) j (pairT N y) ≐ V (colB F) N (pairT j y) := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ (.allImpI ?_))
  simp only [inst2_adB,inst2_shiftBody,inst2_colB,changes_at]
  exact .eqRefl _

theorem sum_over_tests {M : PRAModel} {x : M.V} {F : PTm 3} {C N K : PTm 1}
    (tests : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB F) (pairT j (var 0))) N K) :
    le (ap2 (sumF (oB (changes F))) N (pairT C (var 0))) (K*C) ∈ theory M x := by
  have all := bounded M x (le (inst2 (pB (changes F)) (var 0) (Syn.shift (pairT N (var 0))))
    (Syn.shift K)) trivial C (by
      intro j hj
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      have fit : le N N ∈ theory M x := by ipra_derive []; exact le_refl _
      ipra_derive [h := (tests j hj).prefix fit]
      refine le_congr (.eqTrans ?_ (column_variation F j N (var 0)).eqSymm) (.eqRefl _) h
      simpa only [inst1_var] using pull_variation (colB F) (pairT j (var 0)) N (var 0))
  ipra_derive [all]
  exact le_congr (fubini _ _ _ _).eqSymm (mul_comm _ _) (sum_le_uniform_bound _ all)

#print axioms column_variation
#print axioms sum_over_tests

end LeanProofs.IPRA.Analysis.RowVariation
