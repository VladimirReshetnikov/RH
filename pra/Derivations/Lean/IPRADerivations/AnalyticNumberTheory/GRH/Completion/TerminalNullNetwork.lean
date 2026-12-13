import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteEdge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidencePair

/-! One set of incident tables serves every outgoing and incoming edge. Each inverse permutation places the matching source data at the partner address. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteAt (U M K A B E r s : PTm n) : Site n where
  raw := entry U s
  mark := entry M s
  counts := entry K s
  others := oppositeList U A B s r
  marks := oppositeList M A B s r
  profiles := oppositeList K A B s r
  flags := incidentFlags r
  exponents := incidentExponents E r
  edges := r+r

theorem reads_forward (U M K A B E r s a t h : PTm n)
    (ha : Γ ⊢[PRAAx] lt a r) (forward : Γ ⊢[PRAAx] entry (entry A a) s ≐ t) :
    Γ ⊢[PRAAx] (siteAt U M K A B E r s).reads (siteAt U M K A B E r t) a (entry E a) h :=
  .andI (source_slot r a ha) (.andI (source_exponent E r a ha)
    (.andI (source_list_at M A B s r a t ha forward) (.andI (source_list_at K A B s r a t ha forward)
      (.impI (source_list_at U A B s r a t ha forward).wk))))

theorem reads_backward (U M K A B E r t a s h : PTm n)
    (ha : Γ ⊢[PRAAx] lt a r) (back : Γ ⊢[PRAAx] entry (entry B a) t ≐ s) :
    Γ ⊢[PRAAx] (siteAt U M K A B E r t).reads (siteAt U M K A B E r s) (r+a) (entry E a) h :=
  .andI (partner_slot r a ha) (.andI (partner_exponent E r a ha)
    (.andI (partner_list_at M A B t r a s ha back) (.andI (partner_list_at K A B t r a s ha back)
      (.impI (partner_list_at U A B t r a s ha back).wk))))

/-- The site bases are determined before the choice of edge, rows or marked-index indicator. -/
theorem paired_directions (p D S m J N U M K A B E r Q s a h h' i j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r) (he : Γ ⊢[PRAAx] le (entry E a) J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h') :
    let left := siteAt U M K A B E r s
    let right := siteAt U M K A B E r (entry (entry A a) s)
    Γ ⊢[PRAAx] left.pays right p D S m J N (entry E a) h h' i j I R ⋎
      left.paired right p D S m J N (entry E a) h h' i j := by
  intro left right
  have back := (site_map_at _ _ _ s (route_at A B Q r a perm ha).andE₁ hs).andE₂
  exact left.paid_or_zero right p D S m J N (entry E a) h h' i j a (r+a) I R hp hD he hr hi hj
    (reads_forward U M K A B E r s a _ h' ha (.eqRefl _))
    (reads_backward U M K A B E r _ a s h ha back)
    (source_flag r a ha) (partner_flag r a ha)

#print axioms reads_forward
#print axioms reads_backward
#print axioms paired_directions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
