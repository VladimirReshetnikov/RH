import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCell

/-! Read the full split trace on the very same increasing φ(q) primitive labels as the archimedean trace. The equality before reduction is natural-number equality. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (listed list_length)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label count_exact)
open Totient (totBody inst2_tot phi)

def compactBody : PTm 2 := pw (sndT (var 1)) (label (fstT (var 1)) (var 0))

def compact (q x : PTm n) := ap2 (sumF compactBody) (phi q) (pairT q x)
ipra_subst compact [phi]

theorem compact_at (q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 compactBody i (pairT q x) ≐ pw x (label q i) := by
  ipra_eval [compactBody,subst_label]

theorem compact_step (i q x : PTm n) (h : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] ap2 (sumF compactBody) (rank totBody (succ i) q) (pairT q x) ≐
      ap2 (sumF compactBody) (rank totBody i q) (pairT q x) + inst2 unitBody i (pairT q x) := by
  ipra_rw [rank_succ,unit_at]
  rw [inst2_tot]
  unfold unitTerm
  ipra_cases (eqb_cases (gcd i q) one) as [a,b] with [h]
  · ipra_rw [a,sg_zero,add_zero,zero_mul,add_zero]
  have keep := listed totBody q q i h (by
    rw [inst2_tot]
    exact .impI (succ_ne_zero' _ (b.wk.eqSymm.eqTrans .hyp0)))
  have e := keep.andE₂
  change _ ⊢[PRAAx] label q (rank totBody i q) ≐ i at e
  ipra_rw [b,sg_succ,← succ_eq_add_one,sum_succ',compact_at,e,one_mul]

theorem compact_prefix (x : PTm n) (hk : Γ ⊢[PRAAx] le k q) :
    Γ ⊢[PRAAx] ap2 (sumF compactBody) (rank totBody k q) (pairT q x) ≐
      ap2 (sumF unitBody) k (pairT q x) := by
  ipra_binduct_upto k using [rank]
  · ipra_rw [rank_zero,sum_zero,sum_zero]
  · ipra_step [ih,ht] with [hk] using [rank]
    exact (compact_step _ _ _ (lt_of_lt_of_le ht hk)).eqTrans
      ((congrAdd ih (.eqRefl _)).eqTrans (sum_succ' _ _ _).eqSymm)

theorem compact_trace (q x : PTm n) : Γ ⊢[PRAAx] compact q x ≐ trace q x := by
  have e : Γ ⊢[PRAAx] rank totBody q q ≐ phi q :=
    (list_length totBody q q).eqSymm.eqTrans (count_exact q)
  exact (congrAp2 (sumF compactBody) e.eqSymm (.eqRefl _)).eqTrans (compact_prefix x (le_refl q))

#print axioms compact_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
