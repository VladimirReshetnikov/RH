import IPRADerivations.Combinatorics.FrameMoments.FrameProducts
import IPRADerivations.Combinatorics.GaussianBinomial
import IPRADerivations.Foundations.FiniteLargestFiber
import IPRADerivations.Core.SumTactics

/-! # From ordered frames to Gaussian binomial coefficients

Count ordered frames by their images. Each image has as many bases as the
standard space of the same dimension. Cancel that positive factor in the
natural numbers, before any reduction modulo the characteristic.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorial subst_qFactorial qFactorial_zero qFactorial_succ qFactorial_pos
   qDen qBinom qBinom_spec qBinom_gt_zero)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase stair_succ square)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count class_counts_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d j C : PTm n}

/-- Hold the codimension fixed and increase both dimensions by one. -/
theorem frames_factorial (q j e : PTm n) :
    Γ ⊢[PRAAx] qFactorial q e * frames q (j + e) j ≐ staircase q j * qFactorial q (j + e) := by
  ipra_induct j using [subst_frames,subst_staircase,subst_qFactorial]
  · unfold staircase
    ipra_rw [zero_add,frames_zero,prod_zero] using [subst_frames,subst_qFactorial]
    ipra_ring
  ipra_step [ih] using [subst_frames,subst_staircase,subst_qFactorial]
  ipra_scope i sh Δ shifting [q,e]
  ipra_rw [succ_add,shift,stair_succ,qFactorial_succ] using [subst_frames,subst_qFactorial]
  ipra_lc [q',e',i,Syn.shift] 𝔞 (pw q' i) * 𝔞 (monus (pw q' (succ (i + e'))) one) * natEq ih

theorem frames_diagonal (q j : PTm n) :
    Γ ⊢[PRAAx] frames q j j ≐ staircase q j * qFactorial q j := by
  have h := frames_factorial (Γ := Γ) q j zero
  ipra_rw [add_zero,qFactorial_zero,one_mul] at h using [subst_frames,subst_qFactorial]
  exact h

theorem frames_diagonal_pos (j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (frames q j j) :=
  le_congr (.eqRefl _) (frames_diagonal q j).eqSymm
    (Common.one_le_mul _ _ (square q j (le_trans Common.one_le_two hq)).andE₁ (qFactorial_pos hq j))

/-- Every radix at least two is allowed, including extension field cardinalities.
For `j > d` both sides vanish. -/
theorem frames_qBinom (d j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] frames q d j ≐ frames q j j * qBinom q d j := by
  ipra_cases (lt_or_le d j) as [late,early] with [hq]
  · exact (frames_vanish q late).eqTrans (mul_eq_zero_of_right (qBinom_gt_zero q late)).eqSymm
  have h := frames_factorial (Γ := le j d :: Γ) q j (monus d j)
  ipra_rw [← eq_add_of_le early] at h using [subst_frames,subst_qFactorial]
  have f := qBinom_spec (le_trans Common.one_le_two hq) early
  unfold qDen at f
  refine Common.mul_cancel_eq (Common.pos_of_one_le (qFactorial_pos hq (monus d j))) ?_
  refine h.eqTrans ((congrMul (.eqRefl _) f).eqTrans ?_)
  ipra_rw [frames_diagonal]
  ipra_ring

/-- Cancel a common frame multiplicity in a natural count. -/
theorem count_of_frame_fibers (hq : Γ ⊢[PRAAx] le two q)
    (hf : Γ ⊢[PRAAx] frames q d j ≐ frames q j j * C) :
    Γ ⊢[PRAAx] C ≐ qBinom q d j :=
  Common.mul_cancel_eq (Common.pos_of_one_le (frames_diagonal_pos j hq))
    (hf.eqSymm.eqTrans (frames_qBinom d j hq))

/-- A bounded map from an enumeration of frames to objects, with one full
set of bases over each object, determines the number of objects. -/
theorem count_of_frame_map (f : PTm 2) {M x : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] M ≐ frames q d j)
    (ran : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift C)))
    (fib : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift C) ⟶
      count f (Syn.shift M) (Syn.shift x) (var 0) ≐ Syn.shift (frames q j j))) :
    Γ ⊢[PRAAx] C ≐ qBinom q d j := by
  refine count_of_frame_fibers hq (hm.eqSymm.eqTrans ?_)
  refine (class_counts_total f M C x ran).eqSymm.eqTrans ?_
  refine (SumTactics.sum_const_of _ C (frames q j j) _ ?_).eqTrans (mul_comm _ _)
  simpa only [count,Syn.shift,subst_pairT] using fib

#print axioms frames_qBinom
#print axioms count_of_frame_fibers
#print axioms count_of_frame_map

end LeanProofs.IPRA.Combinatorics.FrameMoments
