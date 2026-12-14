import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Foundations.SequenceEntries

/-! # Filtering a series already supported on one residue class

Equality of decoded entries gives equality of the sequence codes
when both sequences have length N. Any rescaling produces such a
sequence, even if the input code is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_fixed (f : PTm 2) (q F N m a x : PTm n)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N m a (sequence f N x)) :
    Γ ⊢[PRAAx] congruencePart q F N m a (sequence f N x) ≐ sequence f N x := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [supp] using [subst_sequence,subst_congruenceSupport,subst_congruencePart]
  ipra_scope i sh Δ shifting [m,a]
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi,supp]
  · exact congruence_part_keep _ _ _ _ _ _ _ hi same
  · exact (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqTrans
      (congruence_support_at _ _ _ _ _ _ _ supp hi diff).eqSymm

theorem congruence_part_rescale (q F R S N m a P A : PTm n)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetRescale q F R S N P A) ≐ jetRescale q F R S N P A :=
  congruence_part_fixed jetRescaleBody _ _ _ _ _ _ (congruence_support_rescale _ _ _ _ _ _ _ _ _ hA)

#print axioms congruence_part_fixed
#print axioms congruence_part_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
