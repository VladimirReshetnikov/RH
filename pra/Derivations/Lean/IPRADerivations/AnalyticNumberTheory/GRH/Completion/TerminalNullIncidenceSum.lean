import IPRADerivations.Core.PairedData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceMatrix

/-! Sum both ends of every edge. Permuting the incoming contribution and
then exchanging the finite sums counts each directed edge exactly once.
Neither the site count nor the number of edges needs to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundedEdges (E J r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift r) ⟶ le (entry (Syn.shift E) (var 0)) (Syn.shift J))

ipra_subst boundedEdges [subst_up_shift',Syn.up]

theorem paired_columns (p J M K A B E N r a Q : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation (entry A a) (entry B a) Q)
    (ha : Γ ⊢[PRAAx] lt a r) (he : Γ ⊢[PRAAx] le (entry E a) J) :
    let w := pairT Q (siteData p J M K A B E N r)
    Γ ⊢[PRAAx] inst2 (pB siteMatrix) a w + inst2 (pB siteMatrix) (r+a) w ≐
      inst2 (pB directedMatrix) a w := by
  dsimp only
  ipra_rw [pB_at,pB_at,pB_at]
  refine pair_reindex _ _ _ _ _ _ _ _ perm ?_
  ipra_enter [hs] with [perm,ha,he] using [subst_siteData,subst_sitePermutation]
  ipra_rw [site_matrix_at,site_matrix_at,directed_matrix_at]
  exact site_pair _ _ _ _ _ _ _ _ _ _ _ _ perm hs ha he

def siteFees (p J M K A B E N r Q : PTm n) :=
  ap2 (sumF (oB siteMatrix)) Q (pairT (r+r) (siteData p J M K A B E N r))

def directedFees (p J M K A B E N r Q : PTm n) :=
  ap2 (sumF (oB directedMatrix)) Q (pairT r (siteData p J M K A B E N r))

ipra_subst siteFees [subst_siteData]
ipra_subst directedFees [subst_siteData]

theorem incidence_sum (p J M K A B E N r Q : PTm n)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r) :
    Γ ⊢[PRAAx] siteFees p J M K A B E N r Q ≐ directedFees p J M K A B E N r Q := by
  let x := siteData p J M K A B E N r
  refine (fubini siteMatrix Q (r+r) x).eqTrans
    ((sum_split _ r r _).eqTrans (.eqTrans ?_ (fubini directedMatrix Q r x).eqSymm))
  refine Prf.eqSymm (PairedSum.sum_add_of ?_)
  ipra_enter [ha] using [x,subst_siteData]
  ipra_rw [inst2_offB_pair]
  exact (paired_columns _ _ _ _ _ _ _ _ _ _ _ (perm.allOpen.wk.impE ha) ha (limited.allOpen.wk.impE ha)).eqSymm

theorem site_fees_at (p J M K A B E N r s : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB siteMatrix) s (pairT (r+r) (siteData p J M K A B E N r)) ≐
      incidentBill p J (entry M s) (entry K s) (oppositeList M A B s r) (oppositeList K A B s r)
        (incidentFlags r) (incidentExponents E r) N (r+r) := by
  refine (oB_at siteMatrix s (r+r) _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_siteData,subst_edgeData,subst_oppositeList,subst_incidentFlags,
    subst_incidentExponents]
  exact site_row_at _ _ _ _ _ _ _ _ _ _ _

#print axioms paired_columns
#print axioms incidence_sum
#print axioms site_fees_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
