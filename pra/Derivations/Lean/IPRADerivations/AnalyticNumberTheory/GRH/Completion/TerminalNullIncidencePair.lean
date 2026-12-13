import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceRead

/-! The two addresses of one directed edge use the same exponent and the
same ordered pair of endpoint diagrams. The address in the opposite
site is recovered by the inverse permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open TerminalNullChoice (deduction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteMap (A B Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    (lt (entry (Syn.shift A) (var 0)) (Syn.shift Q) ⋏
      entry (Syn.shift B) (entry (Syn.shift A) (var 0)) ≐ var 0))

def sitePermutation (A B Q : PTm n) := siteMap A B Q ⋏ siteMap B A Q

ipra_subst siteMap [subst_up_shift', Syn.up]
ipra_subst sitePermutation [subst_siteMap]

def routes (A B Q r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift r) ⟶
    sitePermutation (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)) (Syn.shift Q))

ipra_subst routes [subst_up_shift', Syn.up,subst_sitePermutation]

theorem route_at (A B Q r a : PTm n) (perm : Γ ⊢[PRAAx] routes A B Q r)
    (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] sitePermutation (entry A a) (entry B a) Q := by
  ipra_elim perm at a with [ha] using [routes,subst_sitePermutation,subst_entry]

theorem site_map_at (A B Q s : PTm n) (perm : Γ ⊢[PRAAx] siteMap A B Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (entry A s) Q ⋏ entry B (entry A s) ≐ s := by
  ipra_elim perm at s with [hs] using [siteMap,subst_entry]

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

#print axioms route_at
#print axioms site_map_at
#print axioms source_record
#print axioms partner_record
#print axioms site_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
