import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Evaluating a packed polynomial in a coefficient algebra

Read the F coefficients of A as natural scalars and sum their multiples
of the powers of X in the target algebra. Its width can differ from F. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def packedEvalTerm : PTm 2 :=
  let qJ := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let XA := fstT (sndT (var 1))
  coeffScale (fstT qJ) (sndT qJ) (entry (sndT XA) (var 0))
    (coeffPower (fstT qJ) (sndT qJ) (fstT rs) (sndT rs) (fstT XA) (var 0))

theorem monic_eval_term (q J r s X A i : PTm n) :
    Γ ⊢[PRAAx] inst2 packedEvalTerm i (crossData q J r s X A zero) ≐
      coeffScale q J (entry A i) (coeffPower q J r s X i) := by
  ipra_eval [packedEvalTerm,crossData,subst_coeffScale,subst_entry,subst_coeffPower]

def packedEval (q J r s X F A : PTm n) :=
  coeffSum packedEvalTerm q J F (crossData q J r s X A zero)
omit [Coefficients] in
ipra_subst packedEval [subst_coeffSum,subst_crossData]

def packedEvalData (q J r s X F : PTm n) := pairT (pairT (pairT q J) (pairT r s)) (pairT X F)
omit [Coefficients] in
ipra_subst packedEvalData

def packedEvalBody : PTm 2 :=
  let qJ := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let XF := sndT (var 1)
  packedEval (fstT qJ) (sndT qJ) (fstT rs) (sndT rs) (fstT XF) (sndT XF) (var 0)

theorem monic_eval_at (q J r s X F A : PTm n) :
    Γ ⊢[PRAAx] inst2 packedEvalBody A (packedEvalData q J r s X F) ≐ packedEval q J r s X F A := by
  ipra_eval [packedEvalBody,packedEvalData,subst_packedEval]

theorem monic_eval_congr (q J r s X F : PTm n) {A B : PTm n} (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] packedEval q J r s X F A ≐ packedEval q J r s X F B := by
  ipra_rw [eq] using [subst_packedEval]

theorem monic_eval_reduced (q J r s X F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q J one (packedEval q J r s X F A) ≐ packedEval q J r s X F A := by
  refine fold_scale packedEvalTerm packedEvalTerm _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_crossData]
  refine (scalar_right_congr _ _ _ (monic_eval_term _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

variable [ModularCoefficients]

theorem packed_eval_zero (q J r s X F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ entry (Syn.shift A) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] packedEval q J r s X F A ≐ coeffZero q J := by
  refine fold_zero packedEvalTerm _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_crossData]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq ?_)
  exact (congrAp2 remF (h.allOpen.wk.impE hi) (.eqRefl _)).eqTrans (rem_zero _)

theorem packed_eval_add (q J r s X F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ entry (Syn.shift C) (var 0) ≐
      rem (entry (Syn.shift A) (var 0) + entry (Syn.shift B) (var 0)) (Syn.shift q))) :
    Γ ⊢[PRAAx] packedEval q J r s X F C ≐
      coeffAdd q J (packedEval q J r s X F A) (packedEval q J r s X F B) := by
  refine fold_add packedEvalTerm packedEvalTerm packedEvalTerm _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_crossData]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [h.allOpen.wk.impE hi] using [subst_coeffScale]
  refine (coeff_scale_rem _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (scalar_add_vec _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm (monic_eval_term _ _ _ _ _ _ _).eqSymm)

theorem packed_eval_scale (q J r s X F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ entry (Syn.shift B) (var 0) ≐
      rem (Syn.shift a * entry (Syn.shift A) (var 0)) (Syn.shift q))) :
    Γ ⊢[PRAAx] packedEval q J r s X F B ≐ coeffScale q J a (packedEval q J r s X F A) := by
  refine Prf.eqSymm (fold_scale packedEvalTerm packedEvalTerm _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_crossData]
  refine Prf.eqSymm ((monic_eval_term _ _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [h.allOpen.wk.impE hi] using [subst_coeffScale]
  refine (coeff_scale_rem _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (scale_mul _ _ _ _ _ hq).eqSymm.eqTrans
    (scalar_right_congr _ _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm)

#print axioms packed_eval_zero
#print axioms packed_eval_add
#print axioms packed_eval_scale
#print axioms monic_eval_term
#print axioms monic_eval_at
#print axioms monic_eval_congr
#print axioms monic_eval_reduced

end LeanProofs.IPRA.Algebra.FiniteSeries
