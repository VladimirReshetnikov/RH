import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.SequenceEntries

/-! # Selecting one degree class termwise in a finite sum

At each retained degree the original sum is unchanged. At every
other degree each summand contributes the zero coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_congr (q F N m a : PTm n) {A B : PTm n} (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] congruencePart q F N m a A ≐ congruencePart q F N m a B := by
  ipra_rw [eq] using [subst_congruencePart]

theorem congruence_part_zero (q F N m a : PTm n) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_congruencePart,subst_jetZero]
  ipra_scope i sh Δ shifting [m,a]
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi]
  · exact congruence_part_keep _ _ _ _ _ _ _ hi same
  · exact (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

theorem congruence_part_add (q F N m a A B : PTm n) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetAdd q F N A B) ≐
      jetAdd q F N (congruencePart q F N m a A) (congruencePart q F N m a B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_congruencePart,subst_jetAdd]
  ipra_scope i sh Δ shifting [m,a]
  refine Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi]
  · refine (congruence_part_keep _ _ _ _ _ _ _ hi same).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqTrans ?_)
    exact sum_congr _ _ (congruence_part_keep _ _ _ _ _ _ _ hi same).eqSymm
      (congruence_part_keep _ _ _ _ _ _ _ hi same).eqSymm
  · refine (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqTrans ((empty_add_empty _ _).eqSymm.eqTrans ?_)
    exact sum_congr _ _ (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqSymm
      (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqSymm

theorem congruence_part_sum (f g : PTm 2) (q F N m a t x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      congruencePart (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift m) (Syn.shift a)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_congruencePart,subst_jetSum]
  · refine (congruence_part_congr _ _ _ _ _ (jet_sum_zero f q F N x)).eqTrans ?_
    exact (congruence_part_zero _ _ _ _ _).eqTrans (jet_sum_zero g q F N y).eqSymm
  · ipra_step [ih,hi] using [subst_congruencePart,subst_jetSum]
    refine (congruence_part_congr _ _ _ _ _ (jet_sum_succ f _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (congruence_part_add _ _ _ _ _ _ _).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

#print axioms congruence_part_congr
#print axioms congruence_part_zero
#print axioms congruence_part_add
#print axioms congruence_part_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
