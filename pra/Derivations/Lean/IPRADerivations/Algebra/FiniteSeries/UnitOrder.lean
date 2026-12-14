import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Finite series equal to one below a specified order

Use the actual tail of the series as witness. This keeps the assertion
bounded when both the precision and the order vary inside iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def unitBelow (q F R S N A a : PTm n) :=
  A ≐ jetAdd q F N (jetUnit q F R S N) (cutBelow q F N A a)
omit [Coefficients] in
ipra_subst unitBelow [subst_jetAdd,subst_jetUnit,subst_cutBelow]

theorem unit_below_of_tail (q F R S N A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd q F N (jetUnit q F R S N) B)
    (van : Γ ⊢[PRAAx] jetVanish q F N B a) :
    Γ ⊢[PRAAx] unitBelow q F R S N A a := by
  refine eq.eqTrans ?_
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,ha,eq,van] using [subst_jetAdd,subst_jetUnit,subst_jetVanish,subst_cutBelow]
  ipra_scope i sh Δ shifting [a,q,F,R,S,N,A]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  ipra_cases (lt_or_le i a') as [early,late] with [hq,ha,eq,van,hi]
  · exact sum_congr _ _ (.eqRefl _) ((jet_vanish_at _ _ _ _ _ _ van hi early).eqTrans
      (jet_vanish_at _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _) hi early).eqSymm)
  · have pos := Common.pos_of_one_le (le_trans ha late)
    have off : le a' i :: Δ ⊢[PRAAx] entry (jetUnit q' F' R' S' N') i ≐ coeffZero q' F' := by
      refine (sequence_decode constantBody hi).eqTrans ?_
      ipra_rw [pos,constant_succ] using [subst_inst2]
    have read := (cut_below_keep q' F' _ A' _ _ hi late).eqTrans
      ((entry_congr eq (.eqRefl i)).eqTrans (jet_add_at _ _ _ _ _ _ hi))
    refine Prf.eqTrans ?_ (sum_congr _ _ (.eqRefl _) read).eqSymm
    refine Prf.eqTrans ?_ (add_assoc_vec _ _ _ _ _ hq)
    exact sum_congr _ _ (off.eqTrans ((empty_add_empty _ _).eqSymm.eqTrans
      (sum_congr _ _ off.eqSymm off.eqSymm))) (.eqRefl _)

theorem unit_below_full (q F R S N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] unitBelow q F R S N A a) (endAt : Γ ⊢[PRAAx] le N a) :
    Γ ⊢[PRAAx] A ≐ jetUnit q F R S N := by
  have nil : Γ ⊢[PRAAx] cutBelow q F N A a ≐ jetZero q F N := by
    refine sequence_eq_of_entries _ _ _ _ _ ?_
    ipra_enter [hi] with [endAt] using [subst_cutBelow,subst_jetZero]
    exact (jet_vanish_at _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _) hi (lt_of_lt_of_le hi endAt)).eqTrans
      (jet_zero_at _ _ _ _ hi).eqSymm
  exact h.eqTrans ((jet_add_congr _ _ _ (.eqRefl _) nil).eqTrans
    ((jet_add_comm _ _ _ _ _).eqTrans (jet_zero_add_unit _ _ _ _ _ hq hF hR)))

#print axioms unit_below_of_tail
#print axioms unit_below_full

end LeanProofs.IPRA.Algebra.FiniteSeries
