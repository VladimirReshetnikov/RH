import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCyclicShift

/-! # Rational sums reindexed by an arbitrary bounded permutation

The summands and the permutation have separate parameters. The
permutation and its inverse are only constrained below the length. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange subst_boundedRange inverseLaw subst_inverseLaw
  range_at inverse_at permutation_sum)
open RationalGaussianEmbedding (subst_embed)
open RationalGaussianRealPart (embedBody embed_congr embed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def permutes (p q : PTm 2) (N z : PTm n) :=
  boundedRange p N z ⋏ boundedRange q N z ⋏ inverseLaw p q N z ⋏ inverseLaw q p N z

ipra_subst permutes [subst_boundedRange,subst_inverseLaw]

def reindexes (f g p : PTm 2) (N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 f (inst2 p (var 0) (Syn.shift z)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst reindexes [Syn.shift_subst,Syn.subst_shift]

theorem reindex_at {f g p : PTm 2} {N x y z i : PTm n}
    (h : Γ ⊢[PRAAx] reindexes f g p N x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f (inst2 p i z) x ≐ inst2 g i y := by
  ipra_elim h at i with [hi] using [reindexes,subst_inst2]

private def left (p : PTm 2) : PTm 2 := inst2 p (var 0) (fstT (var 1))
private def right (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem left_at (p : PTm 2) (i z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (left p) i (pairT z x) ≐ inst2 p i z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (left p) ≐ _
  simp only [left,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 p (.eqRefl i) (fst_pair _ _)

private theorem right_at (f : PTm 2) (i z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (right f) i (pairT z x) ≐ inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (right f) ≐ _
  simp only [right,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f (.eqRefl i) (snd_pair _ _)

private theorem lift_range (x : PTm n) {p : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] boundedRange (left p) N (pairT z x) := by
  unfold boundedRange
  ipra_enter [hi] with [h] using [subst_boundedRange,subst_inst2,subst_pairT]
  exact lt_congr (left_at p _ _ _).eqSymm (.eqRefl _) (range_at p _ _ _ h hi)

private theorem lift_inverse (x : PTm n) {p q : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] inverseLaw p q N z) :
    Γ ⊢[PRAAx] inverseLaw (left p) (left q) N (pairT z x) := by
  unfold inverseLaw
  ipra_enter [hi] with [h] using [subst_inverseLaw,subst_inst2,subst_pairT]
  exact (left_at q _ _ _).eqTrans ((congrInst2 q (left_at p _ _ _) (.eqRefl _)).eqTrans
    (inverse_at p q _ _ _ h hi))

theorem sum_eq {p q f g : PTm 2} {N x y z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z) (h : Γ ⊢[PRAAx] reindexes f g p N x y z) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ RationalFiniteSum.sum g N y := by
  apply RationalCyclicShift.sum_eq_of_embed
  have eq := permutation_sum (right (embedBody f)) (left p) (left q) N (pairT z x)
    (lift_range x perm.andE₁) (lift_range x perm.andE₂.andE₁)
    (lift_inverse x perm.andE₂.andE₂.andE₁) (lift_inverse x perm.andE₂.andE₂.andE₂)
  refine (embed_sum f N x).eqTrans ((Prf.eqTrans eq ?_).eqSymm.eqTrans
    (Prf.eqTrans ?_ (embed_sum g N y).eqSymm))
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi] using [subst_pairT]
    exact right_at _ _ _ _
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [h] using [subst_reindexes,subst_pairT]
    refine (right_at _ _ _ _).eqTrans ((congrInst2 _ (left_at p _ _ _) (.eqRefl _)).eqTrans ?_)
    simpa only [inst2,embedBody,subst_embed] using embed_congr (reindex_at h hi)

#print axioms sum_eq

end LeanProofs.IPRA.Analysis.RationalPermutationSum
