import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.GeneratedModels.FirstZeroTest

/-! # Keeping the first index that covers itself

A zero at (i,j) means that i covers j. Retain j exactly when
the first cover of j on the inclusive prefix is j itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FirstZeroTest (first first_iff first_spec subst_first)

def keep (R : PTm 3) : PTm 2 :=
  eqb (first R (succ (var 0)) (var 0) (var 1)) (var 0)

@[simp] theorem keep_at {n : ℕ} (R : PTm 3) (j y : PTm n) :
    inst2 (keep R) j y = eqb (first R (succ j) j y) j := by
  simp only [keep,inst2,subst_eqb,subst_first,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem keep_iff {M : PRAModel} {x : M.V} (R : PTm 3) (j y : PTm 1) :
    (inst2 (keep R) j y ≐ zero) ∉ theory M x ↔
      (inst3 R j j y ≐ zero) ∈ theory M x ∧
        ∀ i, lt i j ∈ theory M x → (inst3 R i j y ≐ zero) ∉ theory M x := by
  have bound : le j (succ j) ∈ theory M x := by
    ipra_derive []
    exact le_succ_self j
  have prior := first_iff (T := R) (l := j) (y := y) bound
  rw [keep_at,← prior]
  constructor
  · intro h
    have eq := ipra_fact [nz := mem_neg_iff.mpr h] => Common.eq_of_eqb_ne nz
    constructor
    · ipra_derive [eq]
      have hit := (first_spec R (succ j) j y j).andE₂.andE₁.impE
        (lt_congr eq.eqSymm (.eqRefl _) (le_refl (succ j)))
      exact (congrInst3 R eq.eqSymm (.eqRefl j) (.eqRefl y)).eqTrans hit
    · ipra_derive [eq]
      exact le_congr (.eqRefl _) eq.eqSymm (le_refl j)
  · rintro ⟨hit,low⟩
    rcases mem_or_iff.mp (ipra_fact [low] => lt_or_eq_of_le low) with bad | eq
    · have off := ipra_fact [bad] => (first_spec R (succ j) j y j).andE₂.andE₂.impE bad
      exact False.elim (mem_neg_iff.mp off hit)
    · apply mem_neg_iff.mp
      ipra_derive [eq]
      exact .impI ((Common.ne_of_eqb_zero Prf.hyp0).impE eq.eqSymm.wk)

#print axioms keep_at
#print axioms keep_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
