import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidence

/-! Read both endpoints of an edge. The common exponent index is a,
and the opposite label is selected from the corresponding permutation
or inverse. The list P can store marks, diagrams or pairing matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_flag (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (incidentFlags r) a ≐ zero :=
  (flag_at r a (source_slot r a ha)).eqTrans (incoming_source r a ha)

theorem partner_flag_one (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (incidentFlags r) (r+a) ≐ one :=
  (flag_at r _ (partner_slot r a ha)).eqTrans (incoming_partner r a)

theorem partner_flag (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] neg (entry (incidentFlags r) (r+a) ≐ zero) :=
  OrderTactics.ne_zero_of_one_le (le_congr (.eqRefl _) (partner_flag_one r a ha).eqSymm (le_refl _))

theorem source_exponent (E r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (incidentExponents E r) a ≐ entry E a :=
  (exponent_at E r a (source_slot r a ha)).eqTrans (entry_congr (.eqRefl _) (edge_index_source r a ha))

theorem partner_exponent (E r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (incidentExponents E r) (r+a) ≐ entry E a :=
  (exponent_at E r _ (partner_slot r a ha)).eqTrans (entry_congr (.eqRefl _) (edge_index_partner r a))

theorem source_list (P A B s r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (oppositeList P A B s r) a ≐ entry P (entry (entry A a) s) := by
  refine (opposite_list_at P A B s r _ (source_slot r a ha)).eqTrans ?_
  exact entry_congr (.eqRefl _) (entry_congr
    (entry_congr (sel_zero (incoming_source r a ha)) (edge_index_source r a ha)) (.eqRefl _))

theorem partner_list (P A B s r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] entry (oppositeList P A B s r) (r+a) ≐ entry P (entry (entry B a) s) := by
  refine (opposite_list_at P A B s r _ (partner_slot r a ha)).eqTrans ?_
  exact entry_congr (.eqRefl _) (entry_congr
    (entry_congr (sel_one (incoming_partner r a)) (edge_index_partner r a)) (.eqRefl _))

theorem source_list_at (P A B s r a t : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (forward : Γ ⊢[PRAAx] entry (entry A a) s ≐ t) :
    Γ ⊢[PRAAx] entry (oppositeList P A B s r) a ≐ entry P t :=
  (source_list P A B s r a ha).eqTrans (entry_congr (.eqRefl _) forward)

theorem partner_list_at (P A B t r a s : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (backward : Γ ⊢[PRAAx] entry (entry B a) t ≐ s) :
    Γ ⊢[PRAAx] entry (oppositeList P A B t r) (r+a) ≐ entry P s :=
  (partner_list P A B t r a ha).eqTrans (entry_congr (.eqRefl _) backward)

#print axioms source_flag
#print axioms partner_flag_one
#print axioms partner_flag
#print axioms source_exponent
#print axioms partner_exponent
#print axioms source_list
#print axioms partner_list
#print axioms source_list_at
#print axioms partner_list_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
