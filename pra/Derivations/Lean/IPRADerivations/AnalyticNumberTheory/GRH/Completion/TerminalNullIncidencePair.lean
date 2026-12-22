import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeIncident
import IPRADerivations.Foundations.PermutationIncidenceRead
import IPRADerivations.Foundations.PermutationTables

/-! The two addresses of one directed edge use the same exponent and the
same ordered pair of endpoint diagrams. The address in the opposite
site is recovered by the inverse permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open TerminalNullChoice (deduction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.PermutationIncidence
  (incoming edgeIndex flagBody exponentBody lookupSite lookupBody incidentFlags incidentExponents
   oppositeList source_slot partner_slot incoming_source incoming_partner edge_index_source
   edge_index_partner flag_at exponent_at opposite_list_at subst_incoming subst_edgeIndex
   subst_lookupSite subst_incidentFlags subst_incidentExponents subst_oppositeList source_flag
   partner_flag_one partner_flag source_exponent partner_exponent source_list partner_list
   source_list_at partner_list_at)

abbrev siteMap (A B Q : PTm n) := Foundations.PermutationTables.siteMap A B Q
abbrev sitePermutation (A B Q : PTm n) := Foundations.PermutationTables.sitePermutation A B Q
abbrev routes (A B Q r : PTm n) := Foundations.PermutationTables.routes A B Q r

ipra_subst siteMap [Foundations.PermutationTables.subst_siteMap]
ipra_subst sitePermutation [Foundations.PermutationTables.subst_sitePermutation]
ipra_subst routes [Foundations.PermutationTables.subst_routes]

export LeanProofs.IPRA.Foundations.PermutationTables (route_at site_map_at)

theorem source_record (M K A B E s r a t : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (forward : Γ ⊢[PRAAx] entry (entry A a) s ≐ t) :
    Γ ⊢[PRAAx] edgeRecord (oppositeList M A B s r) (oppositeList K A B s r)
      (incidentExponents E r) a (entry E a) (entry M t) (entry K t) :=
  .andI (source_exponent E r a ha) (.andI (source_list_at M A B s r a t ha forward)
    (source_list_at K A B s r a t ha forward))

theorem partner_record (M K A B E t r a s : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (backward : Γ ⊢[PRAAx] entry (entry B a) t ≐ s) :
    Γ ⊢[PRAAx] edgeRecord (oppositeList M A B t r) (oppositeList K A B t r)
      (incidentExponents E r) (r+a) (entry E a) (entry M s) (entry K s) :=
  .andI (partner_exponent E r a ha) (.andI (partner_list_at M A B t r a s ha backward)
    (partner_list_at K A B t r a s ha backward))

def siteEntry (p J M K A B E N r s i : PTm n) :=
  incidentAt p J (entry M s) (entry K s) (oppositeList M A B s r) (oppositeList K A B s r)
    (incidentFlags r) (incidentExponents E r) N i

ipra_subst siteEntry [subst_incidentAt,subst_oppositeList,subst_incidentFlags,subst_incidentExponents]

def directedCost (p J M K A E N s a : PTm n) :=
  let t := entry (entry A a) s
  let e := entry E a
  pw p (monus J e)*deduction (pw p e) (entry M s) (entry M t) (entry K s) (entry K t) N

ipra_subst directedCost [TerminalNullChoice.subst_deduction]

theorem site_pair (p J M K A B E N r s a Q : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation (entry A a) (entry B a) Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r) (he : Γ ⊢[PRAAx] le (entry E a) J) :
    Γ ⊢[PRAAx] siteEntry p J M K A B E N r s a +
      siteEntry p J M K A B E N r (entry (entry A a) s) (r+a) ≐ directedCost p J M K A E N s a := by
  have back := (site_map_at _ _ _ s perm.andE₁ hs).andE₂
  exact paired_incident p J _ _ _ _ _ N _ _ _ _ _ _ _ _ _ _ he
    (source_record M K A B E s r a _ ha (.eqRefl _)) (source_flag r a ha)
    (partner_record M K A B E _ r a s ha back) (partner_flag r a ha)

#print axioms source_record
#print axioms partner_record
#print axioms site_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
