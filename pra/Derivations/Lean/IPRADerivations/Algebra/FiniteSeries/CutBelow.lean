import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Replace the low coefficients of a quotient by zero -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def cutBelowBody : PTm 2 :=
  let z := fstT (var 1)
  let a := fstT (sndT (var 1))
  let E := sndT (sndT (var 1))
  select (eqb (monus a (var 0)) zero) z (entry E (var 0))

def cutBelow (q F N E a : PTm n) :=
  sequence cutBelowBody N (pairT (coeffZero q F) (pairT a E))
omit [Coefficients] in
ipra_subst cutBelow [subst_sequence,subst_coeffZero]

theorem cut_below_at (q F N E a i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (cutBelow q F N E a) i ≐
      select (eqb (monus a i) zero) (coeffZero q F) (entry E i) := by
  refine (sequence_decode cutBelowBody hi).eqTrans ?_
  ipra_eval [cutBelowBody,subst_select,subst_eqb,subst_entry,subst_coeffZero]

theorem cut_below_vanish (q F N E a : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N (cutBelow q F N E a) a := by
  unfold jetVanish
  ipra_enter [hi,low] using [subst_cutBelow]
  exact (cut_below_at _ _ _ _ _ _ hi).eqTrans
    (select_zero _ _ _ (eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ low)))

theorem cut_below_keep (q F N E a i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] le a i) :
    Γ ⊢[PRAAx] entry (cutBelow q F N E a) i ≐ entry E i :=
  (cut_below_at _ _ _ _ _ _ hi).eqTrans (select_one _ _ _ (eqb_of_eq ha))

/-- Preserve an additive equation after zeroing the first a entries of
the witness. No cancellation of the multiplier is needed. -/
theorem cut_below_equation (q F R S N A B X E a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B a)
    (h : Γ ⊢[PRAAx] A ≐ jetAdd q F N B (jetAct q F R S N X E)) :
    Γ ⊢[PRAAx] A ≐ jetAdd q F N B (jetAct q F R S N X (cutBelow q F N E a)) := by
  refine h.eqTrans ?_
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hA,hB,h] using
    [subst_jetVanish,subst_jetAdd,subst_jetAddData,subst_jetAct,subst_cutBelow]
  ipra_scope i sh Δ shifting [a]
  refine (sequence_decode jetAddBody hi).eqSymm.eqTrans (Prf.eqTrans ?_ (sequence_decode jetAddBody hi))
  ipra_cases (lt_or_le i a') as [early,late] with [hA,hB,h,hi]
  · refine (entry_congr h.eqSymm (.eqRefl _)).eqTrans ((jet_vanish_at _ _ _ _ _ _ hA hi early).eqTrans ?_)
    exact (jet_vanish_at _ _ _ _ _ _
      (jet_vanish_add _ _ _ _ _ _ hB (jet_vanish_act _ _ _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _))) hi early).eqSymm
  · refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
    refine sum_congr _ _ (.eqRefl _) ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_)
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (cut_below_keep _ _ _ _ _ _ hi late).eqSymm).eqTrans
      (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm

#print axioms cut_below_at
#print axioms cut_below_vanish
#print axioms cut_below_keep
#print axioms cut_below_equation

end LeanProofs.IPRA.Algebra.FiniteSeries
