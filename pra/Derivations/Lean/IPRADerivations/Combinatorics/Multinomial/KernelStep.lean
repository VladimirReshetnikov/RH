import IPRADerivations.Combinatorics.Multinomial.KernelWeights
import IPRADerivations.Combinatorics.Multinomial.Predecessors
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.Foundations.KroneckerPredecessor

/-! # The last letter of a homogeneous multinomial expansion

For each possible last letter, shift the previous coefficient row by
that letter's place value. The sum of the shifts is the entire next
row, including all zeros at addresses of the wrong degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_le of_lt)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word word_letter word_add)
open LeanProofs.IPRA.Foundations.KroneckerEncoding
  (digitAt lower lower_word lower_add positive_of_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N e t v : PTm n}

theorem append_letter (w : Γ ⊢[PRAAx] word T N e t)
    (room : Γ ⊢[PRAAx] le (succ t) T) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] word T N (e + pw (succ T) v) (succ t) := by
  ipra_rw [succ_eq_add_one t] using [subst_word]
  exact word_add _ _ _ _ _ _ w (word_letter _ _ _ (le_trans (Common.one_le_succ _) room) hv)
    (le_congr (succ_eq_add_one _) (.eqRefl _) room)

def shiftedWeight (T N e t v : PTm n) :=
  below e (pw (succ T) v) zero (kernelWeight T N (monus e (pw (succ T) v)) t)

ipra_subst shiftedWeight

theorem shifted_before (N t : PTm n) (h : Γ ⊢[PRAAx] lt e (pw (succ T) v)) :
    Γ ⊢[PRAAx] shiftedWeight T N e t v ≐ zero := of_lt _ _ h

theorem shifted_after (T N e t v : PTm n) :
    Γ ⊢[PRAAx] shiftedWeight T N (pw (succ T) v + e) t v ≐ kernelWeight T N e t := by
  refine (of_le _ _ (le_add_right _ _)).eqTrans ?_
  ipra_rw [add_monus'] using [subst_kernelWeight]

private theorem word_of_shift (hv : Γ ⊢[PRAAx] lt v N)
    (room : Γ ⊢[PRAAx] le (succ t) T) (lo : Γ ⊢[PRAAx] le (pw (succ T) v) e)
    (w : Γ ⊢[PRAAx] word T N (lower T e v) t) :
    Γ ⊢[PRAAx] word T N e (succ t) ⋏ le one (digitAt T N e v) := by
  have eq : Γ ⊢[PRAAx] lower T e v + pw (succ T) v ≐ e :=
    (add_comm _ _).eqTrans (eq_add_of_le lo).eqSymm
  have h := append_letter w room hv
  ipra_rw [eq] at h using [subst_word]
  exact .andI h (positive_of_add _ _ _ _ _ _ w room hv eq)

theorem shifted_off (hv : Γ ⊢[PRAAx] lt v N) (room : Γ ⊢[PRAAx] le (succ t) T)
    (off : Γ ⊢[PRAAx] neg (word T N e (succ t))) :
    Γ ⊢[PRAAx] shiftedWeight T N e t v ≐ zero := by
  ipra_cases lt_or_le e (pw (succ T) v) as [hi,lo] with [hv,room,off]
  · exact shifted_before _ _ hi
  exact (of_le _ _ lo).eqTrans (kernel_off (.impI
    (off.wk.impE (word_of_shift hv.wk room.wk lo.wk Prf.hyp0).andE₁)))

theorem shifted_on (hv : Γ ⊢[PRAAx] lt v N) (room : Γ ⊢[PRAAx] le (succ t) T)
    (w : Γ ⊢[PRAAx] word T N e (succ t)) :
    Γ ⊢[PRAAx] shiftedWeight T N e t v ≐ mode (succ T) e N v := by
  ipra_cases zero_or_succ (digitAt T N e v) as [z,s] with [hv,room,w]
  · refine Prf.eqTrans ?_ (mode_zero _ _ _ _ z).eqSymm
    ipra_cases lt_or_le e (pw (succ T) v) as [hi,lo] with [hv,room,z]
    · exact shifted_before _ _ hi
    refine (of_le _ _ lo).eqTrans (kernel_off (.impI ?_))
    have pos := (word_of_shift hv.wk room.wk lo.wk Prf.hyp0).andE₂
    exact lt_irrefl zero _ (le_congr (.eqRefl _) z.wk pos)
  have pos := Common.one_le_of_pos s
  have add := lower_add _ _ _ _ _ w room hv pos
  have lo := le_congr (.eqRefl _) add (le_add_left _ _)
  exact (of_le _ _ lo).eqTrans ((kernel_on (lower_word _ _ _ _ _ w room hv pos)).eqTrans
    (mode_of_positive _ _ _ _ pos).eqSymm)

def shiftedBody : PTm 2 :=
  let z := sndT (var 1)
  shiftedWeight (fstT (var 1)) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def shiftedData (T N e t : PTm n) := pairT T (pairT N (pairT e t))
ipra_subst shiftedData

theorem shifted_at (T N e t v : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftedBody v (shiftedData T N e t) ≐ shiftedWeight T N e t v := by
  ipra_eval! [shiftedBody,shiftedData,subst_shiftedWeight]

theorem kernel_step (N e : PTm n) (room : Γ ⊢[PRAAx] le (succ t) T) :
    Γ ⊢[PRAAx] ap2 (sumF shiftedBody) N (shiftedData T N e t) ≐ kernelWeight T N e (succ t) := by
  ipra_cases word_cases T N e (succ t) as [w,off] with [room]
  · refine Prf.eqTrans ?_ ((word_modes_total _ _ _ _ w room).eqTrans (kernel_on w).eqSymm)
    apply sum_congr_bounded
    ipra_enter [hv] with [room,w] using [subst_word,subst_shiftedData]
    exact (shifted_at _ _ _ _ _).eqTrans ((shifted_on hv room w).eqTrans (mode_at _ _ _ _).eqSymm)
  · refine Prf.eqTrans ?_ (kernel_off off).eqSymm
    apply sum_zero_of_bounded
    ipra_enter [hv] with [room,off] using [subst_word,subst_shiftedData]
    exact (shifted_at _ _ _ _ _).eqTrans (shifted_off hv room off)

#print axioms append_letter
#print axioms subst_shiftedWeight
#print axioms shifted_before
#print axioms shifted_after
#print axioms shifted_off
#print axioms shifted_on
#print axioms subst_shiftedData
#print axioms shifted_at
#print axioms kernel_step

end LeanProofs.IPRA.Combinatorics.Multinomial
