import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.CoordinateCopies
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.CoefficientBlocks

/-! # A coordinate copy contributes in just one slot of each Gram block -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def copyGramData (p F R S t m w M W e u v : PTm n) :=
  gramData p F R S (copyMatrix p F t m w M) (copyWeights m w W) e u v
omit [Coefficients] in
ipra_subst copyGramData [subst_gramData,subst_copyMatrix,subst_copyWeights]

def gramBlock (p F R S t m w M W e u v h : PTm n) :=
  coeffSum (offB gramBody) p F w (pairT (w*h) (copyGramData p F R S t m w M W e u v))
omit [Coefficients] in
ipra_subst gramBlock [subst_coeffSum,subst_copyGramData]

theorem copy_gram_entry (p F R S t m w M W e u v h c : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB gramBody) c (pairT (w*h) (copyGramData p F R S t m w M W e u v)) ≐
      gramTerm p F R S (copyMatrix p F t m w M) (copyWeights m w W) e u v (w*h+c) :=
  (inst2_offB_pair _ _ _ _).eqTrans (gram_term_at _ _ _ _ _ _ _ _ _ _)

/-- The right factor of a Gram term restricts the sum to the copy
with the same remainder as v. No assumption on u is needed. -/
theorem gram_block_single (p F R S t m w M W e u v h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hh : Γ ⊢[PRAAx] lt h m)
    (hv : Γ ⊢[PRAAx] lt v (t*w)) (hc : Γ ⊢[PRAAx] lt (rem v w) w) :
    Γ ⊢[PRAAx] gramBlock p F R S t m w M W e u v h ≐
      gramTerm p F R S (copyMatrix p F t m w M) (copyWeights m w W) e u v (w*h+rem v w) := by
  unfold gramBlock
  refine (fold_single_slot _ _ _ _ _ _ hp hc ?_).eqTrans ?_
  · ipra_enter [hi,ne] with [hh,hv] using [subst_copyGramData,rem,subst_coeffZero]
    ipra_scope i sh Δ shifting [p,F,t,m,w,M,h,v]
    have eq := copy_matrix_other p' F' t' m' w' M' h' i v' hh hi hv ne
    refine (copy_gram_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _)
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) eq).eqTrans (empty_product _ _ _ _ _)
  exact (sum_congr _ _ (.eqRefl _) (copy_gram_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans
    (zero_scalar _ _ _ _ hp)

theorem gram_block_same (p F R S t m w M W e u v h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hh : Γ ⊢[PRAAx] lt h m)
    (hu : Γ ⊢[PRAAx] lt u (t*w)) (hv : Γ ⊢[PRAAx] lt v (t*w))
    (hc : Γ ⊢[PRAAx] lt (rem v w) w) (eq : Γ ⊢[PRAAx] rem u w ≐ rem v w) :
    Γ ⊢[PRAAx] gramBlock p F R S t m w M W e u v h ≐
      gramTerm p F R S M W e (quo u w) (quo v w) h := by
  refine (gram_block_single _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hv hc).eqTrans ?_
  have left := copy_matrix_same p F t m w M h _ _ hh hc hu eq
  have right := copy_matrix_same p F t m w M h _ _ hh hc hv (.eqRefl _)
  unfold gramTerm
  ipra_rw [left,right,copy_weights_at _ _ _ _ _ hh hc] using [subst_coeffScale,subst_coeffMul,subst_coeffPower]

theorem gram_block_other (p F R S t m w M W e u v h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hh : Γ ⊢[PRAAx] lt h m)
    (hu : Γ ⊢[PRAAx] lt u (t*w)) (hv : Γ ⊢[PRAAx] lt v (t*w))
    (hc : Γ ⊢[PRAAx] lt (rem v w) w) (ne : Γ ⊢[PRAAx] neg (rem u w ≐ rem v w)) :
    Γ ⊢[PRAAx] gramBlock p F R S t m w M W e u v h ≐ coeffZero p F := by
  refine (gram_block_single _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hv hc).eqTrans ?_
  have left := copy_matrix_other p F t m w M h _ _ hh hc hu ne
  refine (scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _)
  refine (mul_pair_congr _ _ _ _ ?_ (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  ipra_rw [left,Common.pos_of_one_le (pw_one_le hp e),coeff_power_succ,empty_product] using
    [subst_coeffPower,subst_coeffMul]

#print axioms copy_gram_entry
#print axioms gram_block_single
#print axioms gram_block_same
#print axioms gram_block_other

end LeanProofs.IPRA.Algebra.FiniteSeries
