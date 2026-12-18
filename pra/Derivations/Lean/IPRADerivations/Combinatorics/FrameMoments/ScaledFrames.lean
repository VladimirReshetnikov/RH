import IPRADerivations.Combinatorics.FrameMoments.FrameProducts

/-! # Clearing all denominators in the frame interpolation

Multiply the count of j-frames by the unused factors Q^h − 1
for j < h ≤ r. The resulting two-term recursion has no divisions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
  (factors reduced subst_reduced reduced_zero reduced_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q b r j : PTm n}

def tail (q r j : PTm n) := ap2 (prodF (offB factors)) (monus r j) (pairT j q)

def scaled (q r b j : PTm n) := frames q b j * tail q r j

ipra_subst tail
ipra_subst scaled [subst_frames,subst_tail]

theorem tail_split (q : PTm n) (h : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] reduced q r ≐ reduced q j * tail q r j :=
  SumTactics.prod_split_of_le _ h

theorem tail_zero (q r : PTm n) :
    Γ ⊢[PRAAx] tail q r zero ≐ reduced q r :=
  ((tail_split q (zero_le r)).eqTrans ((congrMul (reduced_zero _) (.eqRefl _)).eqTrans (one_mul _))).eqSymm

theorem tail_full (q r : PTm n) : Γ ⊢[PRAAx] tail q r r ≐ one :=
  (congrAp2 _ (monus_self _) (.eqRefl _)).eqTrans (prod_zero _ _)

theorem reduced_positive (j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (reduced q j) := by
  ipra_induct j using [subst_reduced]
  · exact le_congr (.eqRefl _) (reduced_zero _).eqSymm (le_refl _)
  ipra_step [ih] with [hq] using [subst_reduced]
  refine le_congr (.eqRefl _) (reduced_succ _ _).eqSymm (Common.one_le_mul _ _ ih ?_)
  exact Common.one_le_monus_of_lt _ _ (le_trans hq (le_base_pw (Common.one_le_succ _)))

theorem tail_next (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] tail q r j ≐ monus (pw q (succ j)) one * tail q r (succ j) := by
  refine Common.mul_cancel_eq (Common.pos_of_one_le (reduced_positive j hq)) ?_
  exact (tail_split _ (le_of_lt h)).eqSymm.eqTrans ((tail_split _ h).eqTrans
    ((congrMul (reduced_succ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))

theorem scaled_zero (q r b : PTm n) :
    Γ ⊢[PRAAx] scaled q r b zero ≐ reduced q r :=
  (congrMul (frames_zero _ _) (tail_zero _ _)).eqTrans (one_mul _)

theorem scaled_vanish (q r : PTm n) (late : Γ ⊢[PRAAx] lt b j) :
    Γ ⊢[PRAAx] scaled q r b j ≐ zero := mul_eq_zero_of_left (frames_vanish _ late)

theorem scaled_step (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] scaled q r (succ b) (succ j) ≐ scaled q r b (succ j) + pw q b*scaled q r b j := by
  unfold scaled
  ipra_rw [recurrence b j (le_trans Common.one_le_two hq),tail_next hq hj]
  ipra_ring

#print axioms scaled_step

end LeanProofs.IPRA.Combinatorics.FrameMoments
