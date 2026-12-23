import IPRADerivations.Foundations.PermutationIncidenceExchange
import IPRADerivations.Foundations.PermutationTableSums

/-! # Summing functions of relabeled entries

One forward map with a left inverse suffices. In particular, use the
first permutation of a nonempty family to match the two sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationIncidence

open_ipra
open MasterCertificate (entry subst_entry)
open PermutationTables (siteMap routes route_at reindex_left_inverse)
open SequenceEvaluation (applyEntry apply_entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pullback_sum (f : PTm 2) (x : PTm n) {A B M U Q : PTm n}
    (perm : Γ ⊢[PRAAx] siteMap A B Q)
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      entry (Syn.shift M) (entry (Syn.shift A) (var 0)) ≐ entry (Syn.shift U) (var 0))) :
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry f)) Q (pairT U x) ≐
      ap2 (sumF (applyEntry f)) Q (pairT M x) := by
  refine reindex_left_inverse _ _ _ _ _ _ _ perm ?_
  ipra_enter [hs]
  ipra_rw [apply_entry_at,apply_entry_at]
  exact congrInst2 f (read.allOpen.wk.impE hs).eqSymm (.eqRefl _)

theorem exchange_sum (f : PTm 2) (x : PTm n) {A B M U Q r : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry f)) Q (pairT U x) ≐
      ap2 (sumF (applyEntry f)) Q (pairT M x) := by
  have e := exchange_at (u := zero) swap hr
  refine pullback_sum f x (route_at _ _ _ _ zero perm hr).andE₁ ?_
  ipra_enter [hs] with [e] using [subst_exchanges,subst_entry]
  exact (exchanges_at e hs).andE₁

#print axioms pullback_sum
#print axioms exchange_sum

end LeanProofs.IPRA.Foundations.PermutationIncidence
