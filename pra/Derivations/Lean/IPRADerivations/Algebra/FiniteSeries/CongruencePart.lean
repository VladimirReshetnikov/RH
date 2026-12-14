import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # Select one congruence class of exponents in a univariate series

Keep the original coefficient code in each selected degree. The
projection therefore preserves the tangent in the class of one
even for a series whose entries have not been normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def congruencePartBody : PTm 2 :=
  let z := fstT (fstT (var 1))
  let A := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  select (eqb (rem (var 0) m) (rem a m)) z (entry A (var 0))

def congruencePart (q F N m a A : PTm n) :=
  sequence congruencePartBody N (pairT (pairT (coeffZero q F) A) (pairT m a))
omit [Coefficients] in
ipra_subst congruencePart [subst_sequence,subst_coeffZero]

theorem congruence_part_at (q F N m a A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (congruencePart q F N m a A) i ≐
      select (eqb (rem i m) (rem a m)) (coeffZero q F) (entry A i) := by
  refine (sequence_decode congruencePartBody hi).eqTrans ?_
  ipra_eval [congruencePartBody,subst_select,subst_eqb,subst_entry,subst_coeffZero,rem]

theorem congruence_part_keep (q F N m a A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (same : Γ ⊢[PRAAx] rem i m ≐ rem a m) :
    Γ ⊢[PRAAx] entry (congruencePart q F N m a A) i ≐ entry A i :=
  (congruence_part_at _ _ _ _ _ _ _ hi).eqTrans (select_one _ _ _ (eqb_of_eq same))

theorem congruence_part_drop (q F N m a A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (diff : Γ ⊢[PRAAx] neg (rem i m ≐ rem a m)) :
    Γ ⊢[PRAAx] entry (congruencePart q F N m a A) i ≐ coeffZero q F :=
  (congruence_part_at _ _ _ _ _ _ _ hi).eqTrans (select_zero _ _ _ (eqb_of_ne diff))

theorem jet_vanish_of_constant (q F N A : PTm n)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetVanish q F N A one := by
  unfold jetVanish
  ipra_enter [_hi,early] with [init] using [subst_entry,subst_coeffZero]
  ipra_rw [le_antisymm (Common.le_of_lt_succ early) (zero_le _)] using [subst_entry]
  exact init

theorem congruence_part_vanish (q F N m a A b : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N A b) :
    Γ ⊢[PRAAx] jetVanish q F N (congruencePart q F N m a A) b := by
  unfold jetVanish
  ipra_enter [hi,hb] with [low] using [subst_congruencePart,subst_jetVanish]
  ipra_scope i sh Δ shifting [m,a]
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi,hb,low]
  · exact (congruence_part_keep _ _ _ _ _ _ _ hi same).eqTrans (jet_vanish_at _ _ _ _ _ _ low hi hb)
  · exact congruence_part_drop _ _ _ _ _ _ _ hi diff

theorem congruence_part_tangent (q F N m A : PTm n) (hi : Γ ⊢[PRAAx] lt one N) :
    Γ ⊢[PRAAx] entry (congruencePart q F N m one A) one ≐ entry A one :=
  congruence_part_keep _ _ _ _ _ _ _ hi (.eqRefl _)

#print axioms congruence_part_at
#print axioms congruence_part_keep
#print axioms congruence_part_drop
#print axioms jet_vanish_of_constant
#print axioms congruence_part_vanish
#print axioms congruence_part_tangent

end LeanProofs.IPRA.Algebra.FiniteSeries
