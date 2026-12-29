import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing
import IPRADerivations.Foundations.BoundedInverse

/-! # Composition of permutations with separate parameters

For the inverse of a composite, read the second parameter first.
Both maps use the same parameter pair. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse (bounded_right_of_left_inv)
open GaussianRationalPermutationSum (boundedRange inverseLaw range_at inverse_at)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q r s : PTm 2} {N x y : PTm n}

def undoMoved (q s : PTm 2) : PTm 2 :=
  inst2 q (inst2 s (var 0) (sndT (var 1))) (fstT (var 1))

theorem undoMoved_at (q s : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (undoMoved q s) i (pairT x y) ≐ inst2 q (inst2 s i y) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (undoMoved q s) ≐ _
  simp only [undoMoved,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair x y,snd_pair x y] using [subst_inst2]

theorem permutes_moved (h : Γ ⊢[PRAAx] permutes p q N x) (k : Γ ⊢[PRAAx] permutes r s N y) :
    Γ ⊢[PRAAx] permutes (moved p r) (undoMoved q s) N (pairT x y) := by
  have range : Γ ⊢[PRAAx] boundedRange (moved p r) N (pairT x y) := by
    unfold boundedRange
    ipra_enter [hi] with [h,k] using [subst_permutes,subst_inst2,subst_pairT]
    exact lt_congr (moved_at p r _ _ _).eqSymm (.eqRefl _)
      (range_at _ _ _ _ k.andE₁ (range_at _ _ _ _ h.andE₁ hi))
  have left : Γ ⊢[PRAAx] inverseLaw (moved p r) (undoMoved q s) N (pairT x y) := by
    unfold inverseLaw
    ipra_enter [hi] with [h,k] using [subst_permutes,subst_inst2,subst_pairT]
    have mid := range_at _ _ _ _ h.andE₁ hi
    refine (congrInst2 (undoMoved q s) (moved_at p r _ _ _) (.eqRefl _)).eqTrans ?_
    refine (undoMoved_at q s _ _ _).eqTrans ?_
    exact (congrInst2 q (inverse_at _ _ _ _ _ k.andE₂.andE₂.andE₁ mid) (.eqRefl _)).eqTrans
      (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ hi)
  have back := bounded_right_of_left_inv (moved p r) (undoMoved q s) N (pairT x y) (pairT x y)
    range left
  exact .andI range (.andI back.andE₁ (.andI left back.andE₂))

#print axioms permutes_moved

end LeanProofs.IPRA.Analysis.RationalPermutationSum
