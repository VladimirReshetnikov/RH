import IPRADerivations.Algebra.FiniteSeries.Support

/-! # Transfer a weight through one diagonal of a supported convolution

Only pairs inside the support need to be compared. The output scalar
can depend on the diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def convolutionPair (q F R S A B m i : PTm n) :=
  coeffMul q F R S (entry A i) (entry B (monus m i))
omit [Coefficients] in
ipra_subst convolutionPair [subst_coeffMul,subst_entry]

theorem convolution_pair_at (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) i (crossData q F R S A B m) ≐
      convolutionPair q F R S A B m i :=
  (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _))

private theorem transfer_pair (f : PTm 2) (x q F R S N A B C D a m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) (hB : Γ ⊢[PRAAx] jetSupport f x q F N B)
    (hC : Γ ⊢[PRAAx] jetSupport f x q F N C) (hD : Γ ⊢[PRAAx] jetSupport f x q F N D)
    (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (matchPair : Γ ⊢[PRAAx] inst2 f i x ≐ zero ⟶ inst2 f (monus m i) x ≐ zero ⟶
      coeffScale q F a (convolutionPair q F R S A B m i) ≐ convolutionPair q F R S C D m i) :
    Γ ⊢[PRAAx] coeffScale q F a (convolutionPair q F R S A B m i) ≐
      convolutionPair q F R S C D m i := by
  have left := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have right := lt_of_le_of_lt (Common.monus_le_self m i) hm
  ipra_cases (eq_or_ne (inst2 f i x) zero) as [yes,no] with [matchPair,left,right,hA,hB,hC,hD]
  · ipra_cases (eq_or_ne (inst2 f (monus m i) x) zero) as [ok,bad] with [yes,matchPair,right,hB,hD]
    · exact (matchPair.impE yes).impE ok
    have nilB := jet_support_at _ _ _ _ _ _ _ hB right bad
    have nilD := jet_support_at _ _ _ _ _ _ _ hD right bad
    unfold convolutionPair
    ipra_rw [nilB,nilD,empty_product,empty_product,scalar_zero_vec] using [subst_coeffScale,subst_coeffMul]
  · have nilA := jet_support_at _ _ _ _ _ _ _ hA left no
    have nilC := jet_support_at _ _ _ _ _ _ _ hC left no
    unfold convolutionPair
    ipra_rw [nilA,nilC,empty_left_product,empty_left_product,scalar_zero_vec] using [subst_coeffScale,subst_coeffMul]

theorem scaled_convolution (f : PTm 2) (x q F R S N A B C D a m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m N)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) (hB : Γ ⊢[PRAAx] jetSupport f x q F N B)
    (hC : Γ ⊢[PRAAx] jetSupport f x q F N C) (hD : Γ ⊢[PRAAx] jetSupport f x q F N D)
    (pairs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero ⟶
      inst2 f (monus (Syn.shift m) (var 0)) (Syn.shift x) ≐ zero ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (convolutionPair (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0)) ≐
        convolutionPair (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift C) (Syn.shift D) (Syn.shift m) (var 0))) :
    Γ ⊢[PRAAx] coeffScale q F a (entry (jetMul q F R S N A B) m) ≐
      entry (jetMul q F R S N C D) m := by
  refine (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hm).eqSymm
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hA,hB,hC,hD,hm] using [subst_jetSupport,subst_crossData]
  refine (scalar_right_congr _ _ _ (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm
  exact transfer_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC hD hm hi (pairs.allOpen.wk.impE hi)

#print axioms convolution_pair_at
#print axioms scaled_convolution

end LeanProofs.IPRA.Algebra.FiniteSeries
