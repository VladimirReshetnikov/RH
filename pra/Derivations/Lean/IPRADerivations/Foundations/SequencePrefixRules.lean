import IPRADerivations.Foundations.SequencePrefix

/-! # Rules for agreement of two sequences through an index

`sameThrough A B m` says that the entries of index at most `m` of `A` and `B`
are equal. This module collects the rules that every use of the relation
needs and that were proved again in each place:

* it is reflexive, symmetric and transitive, and it holds between provably
  equal sequences (`same_through_refl`, `same_through_of_eq`,
  `same_through_symm`, `same_through_trans`);
* it is monotone in the index (`same_through_mono`);
* the two forms with a strict bound, which are the hypotheses of the lemmas
  that compare two coded sequences entry by entry: agreement through `m`
  gives agreement below `m` and below `succ m`, and agreement below `succ m`
  gives agreement through `m` (`same_below_of_through`,
  `same_below_succ_of_through`, `same_through_of_below_succ`);
* a sequence computed at two lengths, and two sequences with pointwise equal
  bodies (`same_through_sequence`, `same_through_sequence_congr`). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.SequencePrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_through_refl (A m : PTm n) : Γ ⊢[PRAAx] sameThrough A A m := by
  unfold sameThrough
  ipra_enter [hl]
  exact .eqRefl _

theorem same_through_of_eq {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) (m : PTm n) :
    Γ ⊢[PRAAx] sameThrough A B m := by
  ipra_rw [h] using [subst_sameThrough]
  exact same_through_refl B m

theorem same_through_symm {A B m : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] sameThrough B A m := by
  unfold sameThrough
  ipra_enter [hl] with [h] using [subst_sameThrough]
  exact (same_through_at h hl).eqSymm

theorem same_through_trans {A B C m : PTm n} (h₁ : Γ ⊢[PRAAx] sameThrough A B m)
    (h₂ : Γ ⊢[PRAAx] sameThrough B C m) : Γ ⊢[PRAAx] sameThrough A C m := by
  unfold sameThrough
  ipra_enter [hl] with [h₁,h₂] using [subst_sameThrough]
  exact (same_through_at h₁ hl).eqTrans (same_through_at h₂ hl)

/-- Agreement through `m` gives agreement through every smaller index. -/
theorem same_through_mono {A B m k : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B m)
    (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] sameThrough A B k := by
  unfold sameThrough
  ipra_enter [hl] with [h,hk] using [subst_sameThrough]
  exact same_through_at h (le_trans hl hk)

/-- Agreement through `m`, as agreement of the entries of index below `m`. -/
theorem same_below_of_through {A B m : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0)) := by
  ipra_enter [hl] with [h] using [subst_sameThrough]
  exact same_through_at h (le_of_lt hl)

/-- Agreement through `m`, as agreement of the entries of index below `succ m`. -/
theorem same_below_succ_of_through {A B m : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0)) := by
  ipra_enter [hl] with [h] using [subst_sameThrough]
  exact same_through_at h (Common.le_of_lt_succ hl)

/-- Agreement of the entries of index below `succ m` is agreement through `m`. -/
theorem same_through_of_below_succ {A B m : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] sameThrough A B m := by
  unfold sameThrough
  ipra_enter [hl]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hl)

/-- A sequence computed at two lengths agrees with itself through every index below both. -/
theorem same_through_sequence (f : PTm 2) (N M x j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (sequence f N x) (sequence f M x) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM] using [subst_sequence]
  exact (sequence_decode f (lt_of_le_of_lt hl hN)).eqTrans
    (sequence_decode f (lt_of_le_of_lt hl hM)).eqSymm

/-- Two sequences whose bodies agree at every index up to `j` agree through `j`. -/
theorem same_through_sequence_congr (f g : PTm 2) (N M x y j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (body : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift j) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sameThrough (sequence f N x) (sequence g M y) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM] using [subst_sequence]
  exact (sequence_decode f (lt_of_le_of_lt hl hN)).eqTrans
    ((body.allOpen.wk.impE hl).eqTrans (sequence_decode g (lt_of_le_of_lt hl hM)).eqSymm)

#print axioms same_through_refl
#print axioms same_through_of_eq
#print axioms same_through_symm
#print axioms same_through_trans
#print axioms same_through_mono
#print axioms same_below_of_through
#print axioms same_below_succ_of_through
#print axioms same_through_of_below_succ
#print axioms same_through_sequence
#print axioms same_through_sequence_congr

end LeanProofs.IPRA.Foundations.SequencePrefix
