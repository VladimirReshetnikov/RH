import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.TwoTerms
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ProgressionGap

/-! # The linear and first nonlinear terms after selection

The bound applies to truncated inputs too. Neither selected
coefficient needs to be supplied beyond the truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_two_terms (q F N I g P b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le two I)
    (first : Γ ⊢[PRAAx] lt one N ⟶ entry g one ≐ P)
    (second : Γ ⊢[PRAAx] lt (succ I) N ⟶ entry g (succ I) ≐ b) :
    let G := congruencePart q F N I one g
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) G ≐ jetAdd q F N
      (jetAdd q F N (jetMonomial q F N (succ I) b) (cutBelow q F N G (I + succ I)))
      (jetMonomial q F N one P) := by
  have pos := le_trans Common.one_le_two hi
  have bound : Γ ⊢[PRAAx] lt (succ I) (I + succ I) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (succ I) pos)
  refine jet_two_terms _ _ _ _ _ _ _ _ _ hq (Common.succ_le_succ pos) bound ?_ ?_ ?_
  · exact .impI ((congruence_part_tangent _ _ _ _ _ .hyp0).eqTrans (first.wk.impE .hyp0))
  · exact .impI ((congruence_part_keep _ _ _ _ _ _ _ .hyp0 (succ_same_class _ pos.wk)).eqTrans
      (second.wk.impE .hyp0))
  · ipra_enter [hj,early,left,right] with [hi] using [subst_congruencePart]
    ipra_scope j sh Δ shifting [I]
    ipra_cases (eq_or_ne (rem j I') (rem one I')) as [same,diff] with [hi,hj,early,left,right]
    · ipra_cases (first_two_in_class I' j hi same early) as [hit,hit] with [left,right]
      · exact .botE _ (left.impE hit.eqSymm)
      · exact .botE _ (right.impE hit.eqSymm)
    · exact congruence_part_drop _ _ _ _ _ _ _ hj diff

#print axioms congruence_part_two_terms

end LeanProofs.IPRA.Algebra.FiniteSeries
