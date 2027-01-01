import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Extending a permutation by a fixed initial block

The first p positions stay fixed. Shift the given permutation and
its inverse to act on the following N positions. Either interval
may be empty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationTables

open_ipra
open IntervalBranch (below subst_below of_lt of_le)
open MasterCertificate (entry entry_congr subst_entry sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B i : PTm n}

private def prefixBody : PTm 2 :=
  let p := fstT (var 1)
  below (var 0) p (var 0) (p + entry (sndT (var 1)) (monus (var 0) p))

def prefixTable (p N A : PTm n) := sequence prefixBody (p+N) (pairT p A)

ipra_subst prefixTable

private theorem prefix_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i (p+N)) :
    Γ ⊢[PRAAx] entry (prefixTable p N A) i ≐ below i p i (p + entry A (monus i p)) := by
  ipra_seq hi [prefixBody,subst_below,subst_entry]

theorem prefix_first (N A : PTm n) (hi : Γ ⊢[PRAAx] lt i p) :
    Γ ⊢[PRAAx] entry (prefixTable p N A) i ≐ i :=
  (prefix_at A (Order.lt_add_right N hi)).eqTrans (of_lt _ _ hi)

theorem prefix_last (p A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (prefixTable p N A) (p+i) ≐ p + entry A i :=
  (prefix_at A (Order.add_lt_add_left p hi)).eqTrans
    ((of_le _ _ (le_add_right p i)).eqTrans
      (congrAdd (.eqRefl _) (entry_congr (.eqRefl _) (add_monus' i p))))

theorem prefix_site_map (p : PTm n) (h : Γ ⊢[PRAAx] siteMap A B N) :
    Γ ⊢[PRAAx] siteMap (prefixTable p N A) (prefixTable p N B) (p+N) := by
  unfold siteMap
  ipra_enter [hi] with [h] using [subst_prefixTable,subst_siteMap,subst_entry]
  ipra_scope i sh Δ shifting [p,N,A,B]
  ipra_cases (lt_or_le i p') as [first,last] with [h,hi]
  · have e := prefix_first N' A' first
    exact .andI (lt_congr e.eqSymm (.eqRefl _) hi)
      ((entry_congr (.eqRefl _) e).eqTrans (prefix_first N' B' first))
  · have hj := Order.monus_lt_of_le_of_lt_add last hi
    have e := site_map_at _ _ _ _ h hj
    have fwd := (entry_congr (.eqRefl _) (eq_add_of_le last)).eqTrans (prefix_last p' A' hj)
    have rev := (prefix_last p' B' e.andE₁).eqTrans (congrAdd (.eqRefl _) e.andE₂)
    exact .andI (lt_congr fwd.eqSymm (.eqRefl _) (Order.add_lt_add_left p' e.andE₁))
      ((entry_congr (.eqRefl _) fwd).eqTrans (rev.eqTrans (eq_add_of_le last).eqSymm))

theorem prefix_permutation (p : PTm n) (perm : Γ ⊢[PRAAx] sitePermutation A B N) :
    Γ ⊢[PRAAx] sitePermutation (prefixTable p N A) (prefixTable p N B) (p+N) :=
  .andI (prefix_site_map p perm.andE₁) (prefix_site_map p perm.andE₂)

#print axioms subst_prefixTable
#print axioms prefix_at
#print axioms prefix_first
#print axioms prefix_last
#print axioms prefix_site_map
#print axioms prefix_permutation

end LeanProofs.IPRA.Foundations.PermutationTables
