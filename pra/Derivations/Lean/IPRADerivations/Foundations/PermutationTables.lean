import IPRADerivations.Foundations.SequenceEntries

/-! # Tables of mutually inverse permutations

An entry of the forward table is in range and the reverse table
recovers its index. Check the two directions at each position in
a family of tables. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationTables

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteMap (A B Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    (lt (entry (Syn.shift A) (var 0)) (Syn.shift Q) ⋏
      entry (Syn.shift B) (entry (Syn.shift A) (var 0)) ≐ var 0))

def sitePermutation (A B Q : PTm n) := siteMap A B Q ⋏ siteMap B A Q

ipra_subst siteMap [subst_entry,Syn.subst_shift,Syn.shift_subst]
ipra_subst sitePermutation [subst_siteMap]

def routes (A B Q r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift r) ⟶
    sitePermutation (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)) (Syn.shift Q))

ipra_subst routes [subst_entry,Syn.subst_shift,Syn.shift_subst,subst_sitePermutation]

theorem route_at (A B Q r a : PTm n) (perm : Γ ⊢[PRAAx] routes A B Q r)
    (ha : Γ ⊢[PRAAx] lt a r) :
    Γ ⊢[PRAAx] sitePermutation (entry A a) (entry B a) Q := by
  ipra_elim perm at a with [ha] using [routes,subst_sitePermutation,subst_entry]

theorem site_map_at (A B Q s : PTm n) (perm : Γ ⊢[PRAAx] siteMap A B Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (entry A s) Q ⋏ entry B (entry A s) ≐ s := by
  ipra_elim perm at s with [hs] using [siteMap,subst_entry]

theorem site_map_range (T B Q : PTm n) (perm : Γ ⊢[PRAAx] siteMap T B Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶ lt (entry (Syn.shift T) (var 0)) (Syn.shift Q)) := by
  ipra_enter [hu] with [perm] using [subst_siteMap]
  exact (site_map_at _ _ _ _ perm hu).andE₁

#print axioms route_at
#print axioms site_map_at
#print axioms site_map_range

end LeanProofs.IPRA.Foundations.PermutationTables
