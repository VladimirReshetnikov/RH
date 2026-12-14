import IPRADerivations.Algebra.FiniteSeries.DegreeActions
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # The Euler operator on a packed series

Multiply each stored coefficient by the total degree read from
its block. This operation preserves the support mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordEuler (q F d L A : PTm n) :=
  degreeWeights (var 0) q F d L A zero
omit [Coefficients] in
ipra_subst wordEuler [subst_degreeWeights]

theorem word_euler_congr (q F d L : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] wordEuler q F d L A ≐ wordEuler q F d L B := by
  ipra_rw [e] using [subst_wordEuler]

theorem word_euler_at (q F d L A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (wordEuler q F d L A) i ≐
      coeffScale q F (quo i (wordBlock d L)) (entry A i) := by
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_eval [subst_coeffScale]

theorem word_euler_support (q F d L A : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (wordEuler q F d L A) :=
  degree_weights_support _ _ _ _ _ _ _ hA

theorem word_euler_add (q F d L A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    let E := wordEuler q F d L
    Γ ⊢[PRAAx] E (jetAdd q F N A B) ≐ jetAdd q F N (E A) (E B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_wordEuler,subst_wordLength,subst_jetAdd]
  refine (word_euler_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (word_euler_at _ _ _ _ _ _ hi).eqSymm (word_euler_at _ _ _ _ _ _ hi).eqSymm)

variable [ModularCoefficients]

theorem word_euler_const (q F d L X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetConst q F N X) ≐ jetZero q F N := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_wordEuler,subst_wordLength,subst_jetConst,subst_jetZero]
  refine (word_euler_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  unfold jetConst
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  ipra_cases (zero_or_succ (var 0)) as [u,s] with [hq]
  · ipra_rw [u,quo_zero] using [subst_coeffScale,subst_inst2,quo]
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2,quo]
    exact scalar_zero_vec _ _ _

theorem word_euler_unit (q F R S d L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetUnit q F R S N) ≐ jetZero q F N :=
  word_euler_const _ _ _ _ _ hq

#print axioms word_euler_congr
#print axioms word_euler_at
#print axioms word_euler_support
#print axioms word_euler_add
#print axioms word_euler_const
#print axioms word_euler_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
