import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Sampling columns of a signed table before summing

The sampled column indices can repeat. If each row sums to zero over
the sample, so does the vector of column totals. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedSampledColumns

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {t : PTm 2} {A : ZB3} {M N x y : PTm n}

private def entry (t a : PTm 2) : PTm 2 :=
  inst2 a (inst2 t (var 0) (fstT (var 1))) (sndT (var 1))

def sample (t : PTm 2) (f : ZB) : ZB := ⟨entry t f.pos, entry t f.neg⟩

private theorem entry_at (t a : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (entry t a) j (pairT y x) ≐ inst2 a (inst2 t j y) x := by
  ipra_eval [entry,subst_inst2]
  exact congrInst2 a (congrInst2 t (.eqRefl j) (fst_pair y x)) (snd_pair y x)

theorem sample_at (t : PTm 2) (f : ZB) (j x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sample t f).val j (pairT y x)) (f.val (inst2 t j y) x) :=
  ZT.eq_of_parts (entry_at _ _ _ _ _) (entry_at _ _ _ _ _)

private def part (t : PTm 2) (a : PTm 3) : PTm 3 :=
  inst3 a (var 0) (inst2 t (var 1) (fstT (var 2))) (sndT (var 2))

def sampled (t : PTm 2) (A : ZB3) : ZB3 := ⟨part t A.pos, part t A.neg⟩

private theorem part_at (t : PTm 2) (a : PTm 3) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (part t a) i j (pairT y x) ≐ inst3 a i (inst2 t j y) x := by
  ipra_eval [part,subst_inst3,subst_inst2]
  change Γ ⊢[PRAAx] inst3 a i (inst2 t j (fstT (pairT y x))) (sndT (pairT y x)) ≐ _
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_inst3]

theorem sampled_at (t : PTm 2) (A : ZB3) (i j x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sampled t A).val i j (pairT y x)) (A.val i (inst2 t j y) x) :=
  ZT.eq_of_parts (part_at _ _ _ _ _ _) (part_at _ _ _ _ _ _)

theorem sampled_row (t : PTm 2) (A : ZB3) (i j x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sampled t A).rowBody.val j (pairT i (pairT y x)))
      (A.val i (inst2 t j y) x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.rowBody_val _ _ _ _)]
  exact ZT.toZ_eq (sampled_at _ _ _ _ _ _)

theorem sampled_cols (t : PTm 2) (A : ZB3) (M j x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sampled t A).cols.val j (pairT M (pairT y x)))
      (A.cols.val (inst2 t j y) (pairT M x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),ZT.toZ_eq (ZB3.cols_val _ _ _ _)]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] using [subst_inst2,ZT.subst_eq,ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),ZT.toZ_eq (ZB3.colBody_val _ _ _ _)]
  exact ZT.toZ_eq (sampled_at _ _ _ _ _ _)

theorem cancel_columns (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq ((sampled t A).rowBody.sum (Syn.shift N) (pairT (var 0) (Syn.shift x))) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq ((sampled t A).cols.sum N (pairT M x)) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [← ZB3.toZ_fubini]
  refine (ZB.toZ_sum_zero_of_all _ _ _ ?_).trans (by simp)
  ipra_enter [hi] using [ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.rows_val _ _ _ _)]
  exact ZT.toZ_eq (h.allOpen.wk.impE hi)

#print axioms sample_at
#print axioms sampled_at
#print axioms sampled_row
#print axioms sampled_cols
#print axioms cancel_columns

end LeanProofs.IPRA.Foundations.SignedSampledColumns
