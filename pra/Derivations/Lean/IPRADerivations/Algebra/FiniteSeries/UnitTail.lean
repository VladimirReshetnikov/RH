import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Separate the constant unit from a normalized jet

The operation that removes the constant term works at every precision.
Reading that term back requires at least one retained coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_unit_at_zero (q F R S N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (jetUnit q F R S N) zero ≐ coeffUnit q F R S :=
  (sequence_decode constantBody (i := zero) hN).eqTrans (constant_zero _ _ _)

theorem jet_unit_tail (q F R S N A : PTm n)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ A) :
    Γ ⊢[PRAAx] jetVanish q F N (cutBelow q F N A one) one ⋏
      A ≐ jetAdd q F N (jetUnit q F R S N) (cutBelow q F N A one) := by
  refine .andI (cut_below_vanish _ _ _ _ _) (norm.eqSymm.eqTrans ?_)
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [init] using [subst_entry,subst_coeffUnit,subst_jetAdd,subst_jetZero,
    subst_jetUnit,subst_cutBelow]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [init,hi]
  · have live := lt_congr z (.eqRefl _) hi
    ipra_rw [z] using [subst_entry,subst_coeffAdd]
    refine (add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ ?_ ?_)
    · exact init.eqTrans (jet_unit_at_zero _ _ _ _ _ live).eqSymm
    · exact (jet_vanish_at _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _) live (le_refl one)).eqSymm
  · refine sum_congr _ _ ?_ (cut_below_keep _ _ _ _ _ _ hi (Common.one_le_of_pos s)).eqSymm
    refine Prf.eqSymm ((sequence_decode constantBody hi).eqTrans ?_)
    ipra_rw [s,constant_succ] using [subst_inst2]

theorem jet_unit_tail_zero (q F R S N T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] jetVanish q F N T one) :
    Γ ⊢[PRAAx] entry (jetAdd q F N (jetUnit q F R S N) T) zero ≐ coeffUnit q F R S := by
  have live : Γ ⊢[PRAAx] lt zero N := hN
  have zeroT := jet_vanish_at _ _ _ _ _ zero hT live (le_refl one)
  refine (entry_congr (jet_add_comm _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_add_at _ _ _ _ _ _ live).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_unit_at_zero _ _ _ _ _ hN)
  refine Prf.eqTrans ?_ (entry_congr (jet_zero_add_unit _ _ _ _ _ hq hF hR) (.eqRefl _))
  refine Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ live).eqSymm
  exact sum_congr _ _ (zeroT.eqTrans (jet_zero_at _ _ _ _ live).eqSymm) (.eqRefl _)

#print axioms jet_unit_at_zero
#print axioms jet_unit_tail
#print axioms jet_unit_tail_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
