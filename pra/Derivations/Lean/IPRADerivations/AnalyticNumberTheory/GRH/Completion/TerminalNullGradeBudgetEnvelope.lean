import IPRADerivations.Foundations.PermutationIncidenceCounts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetDirection

/-! A common envelope for all edges. At each site the mark is
positive precisely when some incoming or outgoing neighbor is marked. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalNullChoice (marked)

export LeanProofs.IPRA.Foundations.PermutationIncidence.Neighbors
  (flagBody flags flagsBody envelope envelope_at marked_cap neighbor_le subst_flags subst_envelope)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (a : FamilyNetwork n)

def opposite := envelope a.marks a.forward a.inverse a.Q a.r

def partner (u s : PTm n) := entry (entry a.forward u) s

theorem both_ends (s u : PTm n) (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hu : Γ ⊢[PRAAx] lt u a.r) :
    let t := partner a u s
    Γ ⊢[PRAAx] lt t a.Q ⋏ le (marked (entry a.marks t)) (marked (entry (opposite a) s)) ⋏
      le (marked (entry a.marks s)) (marked (entry (opposite a) t)) := by
  intro t
  have r := site_map_at _ _ _ s (route_at _ _ _ _ u perm hu).andE₁ hs
  exact .andI r.andE₁ (.andI
    (neighbor_le _ _ _ _ _ _ _ _ hs (source_slot _ _ hu) (source_list _ _ _ _ _ _ hu))
    (neighbor_le _ _ _ _ _ _ _ _ r.andE₁ (partner_slot _ _ hu)
      (partner_list_at _ _ _ _ _ _ _ hu r.andE₂)))

#print axioms envelope_at
#print axioms marked_cap
#print axioms neighbor_le
#print axioms both_ends

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
