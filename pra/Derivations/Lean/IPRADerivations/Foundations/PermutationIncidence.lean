import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics

/-! Canonical incident slots at a site. The first r point forward under the
edge permutations. The last r point backward under their inverses. The
same indexing works for any table of vertex data. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Foundations.PermutationIncidence

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def incoming (r i : PTm n) := eqb (monus r i) zero
def edgeIndex (r i : PTm n) := sel (incoming r i) (monus i r) i

ipra_subst incoming
ipra_subst edgeIndex [sel,subst_incoming]

def flagBody : PTm 2 := incoming (var 1) (var 0)

def exponentBody : PTm 2 :=
  entry (fstT (var 1)) (edgeIndex (sndT (var 1)) (var 0))

def lookupSite (P A B s r i : PTm n) :=
  let route := sel (incoming r i) B A
  entry P (entry (entry route (edgeIndex r i)) s)

ipra_subst lookupSite [sel,subst_entry,subst_incoming,subst_edgeIndex]

def lookupBody : PTm 2 :=
  let z := var 1
  let u := fstT (sndT z)
  let v := sndT (sndT z)
  lookupSite (fstT z) (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

def incidentFlags (r : PTm n) := sequence flagBody (r+r) r
def incidentExponents (E r : PTm n) := sequence exponentBody (r+r) (pairT E r)
def oppositeList (P A B s r : PTm n) :=
  sequence lookupBody (r+r) (pairT P (pairT (pairT A B) (pairT s r)))

ipra_subst incidentFlags [subst_sequence]
ipra_subst incidentExponents [subst_sequence]
ipra_subst oppositeList [subst_sequence]

theorem source_slot (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] lt a (r+r) := lt_of_lt_of_le ha (le_add_right _ _)

theorem partner_slot (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] lt (r+a) (r+r) :=
  le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left r ha)

theorem incoming_source (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] incoming r a ≐ zero :=
  eqb_of_ne (OrderTactics.ne_zero_of_one_le (Common.one_le_monus_of_lt a r ha))

theorem incoming_partner (r a : PTm n) : Γ ⊢[PRAAx] incoming r (r+a) ≐ one :=
  eqb_of_eq (monus_add r a)

theorem edge_index_source (r a : PTm n) (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] edgeIndex r a ≐ a := sel_zero (incoming_source r a ha)

theorem edge_index_partner (r a : PTm n) : Γ ⊢[PRAAx] edgeIndex r (r+a) ≐ a :=
  (sel_one (incoming_partner r a)).eqTrans (add_monus' a r)

theorem flag_at (r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (r+r)) :
    Γ ⊢[PRAAx] entry (incidentFlags r) i ≐ incoming r i := by
  refine (sequence_decode flagBody hi).eqTrans ?_
  ipra_eval [flagBody]

theorem exponent_at (E r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (r+r)) :
    Γ ⊢[PRAAx] entry (incidentExponents E r) i ≐ entry E (edgeIndex r i) := by
  refine (sequence_decode exponentBody hi).eqTrans ?_
  ipra_eval [exponentBody]

theorem opposite_list_at (P A B s r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (r+r)) :
    Γ ⊢[PRAAx] entry (oppositeList P A B s r) i ≐ lookupSite P A B s r i := by
  refine (sequence_decode lookupBody hi).eqTrans ?_
  ipra_eval [lookupBody,subst_lookupSite]

#print axioms source_slot
#print axioms partner_slot
#print axioms incoming_source
#print axioms incoming_partner
#print axioms edge_index_source
#print axioms edge_index_partner
#print axioms flag_at
#print axioms exponent_at
#print axioms opposite_list_at

end LeanProofs.IPRA.Foundations.PermutationIncidence
