import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Foundations.SequenceEntries

/-! # Coefficient actions commute with selection of a residue class

Multiplication by a fixed coefficient acts independently in each
degree and preserves the zero coefficient in every discarded degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_action (q F R S N m a C A : PTm n) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetAct q F R S N C A) ≐
      jetAct q F R S N C (congruencePart q F N m a A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_congruencePart,subst_jetAct]
  ipra_scope i sh Δ shifting [m,a]
  refine Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi]
  · refine (congruence_part_keep _ _ _ _ _ _ _ hi same).eqTrans ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_)
    exact mul_pair_congr _ _ _ _ (.eqRefl _) (congruence_part_keep _ _ _ _ _ _ _ hi same).eqSymm
  · refine (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqTrans (Prf.eqSymm ?_)
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (congruence_part_drop _ _ _ _ _ _ _ hi diff)).eqTrans
      (empty_product _ _ _ _ _)

theorem congruence_part_action_fixed (q F R S N m a C A : PTm n)
    (fix : Γ ⊢[PRAAx] jetAct q F R S N C A ≐ A) :
    Γ ⊢[PRAAx] jetAct q F R S N C (congruencePart q F N m a A) ≐ congruencePart q F N m a A := by
  refine (congruence_part_action _ _ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  ipra_rw [fix] using [subst_congruencePart]

#print axioms congruence_part_action
#print axioms congruence_part_action_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
