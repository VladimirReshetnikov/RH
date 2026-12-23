import IPRADerivations.Foundations.PermutationIncidenceExchange
import IPRADerivations.Foundations.SequenceDefaults

/-! # Constant labels on a family of permutations

Only the labels within the common domain matter. The table itself
need not be a sequence of length equal to the size of the domain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationIncidence

open_ipra
open MasterCertificate (entry subst_entry)
open SequenceComposition (entry_congr entry_zero)
open PermutationTables (routes subst_routes route_at subst_siteMap site_map_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantOn (M Q c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶ entry (Syn.shift M) (var 0) ≐ Syn.shift c)
ipra_subst constantOn [Syn.subst_shift,Syn.shift_subst]

theorem constant_at {M Q c s : PTm n} (fixed : Γ ⊢[PRAAx] constantOn M Q c)
    (hs : Γ ⊢[PRAAx] lt s Q) : Γ ⊢[PRAAx] entry M s ≐ c := by
  ipra_elim fixed at s with [hs] using [constantOn,subst_entry]

theorem constant_of_zero (Q : PTm n) {M : PTm n} (empty : Γ ⊢[PRAAx] M ≐ zero) :
    Γ ⊢[PRAAx] constantOn M Q zero := by
  unfold constantOn
  ipra_enter [_hs] with [empty] using [subst_entry]
  exact (entry_congr empty (.eqRefl _)).eqTrans (entry_zero _)

theorem constant_exchange {A B M Q r c : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (fixed : Γ ⊢[PRAAx] constantOn M Q c) :
    Γ ⊢[PRAAx] exchangeFamily A M M Q r := by
  unfold exchangeFamily
  ipra_enter [hu] with [perm,fixed] using [subst_routes,subst_constantOn,subst_exchanges,subst_entry]
  have range := (route_at _ _ _ _ _ perm hu).andE₁
  unfold exchanges
  ipra_enter [hs] with [range,fixed] using [subst_siteMap,subst_constantOn,subst_entry]
  have ht := (site_map_at _ _ _ _ range hs).andE₁
  have same := (constant_at fixed ht).eqTrans (constant_at fixed hs).eqSymm
  exact .andI same same

#print axioms constant_at
#print axioms constant_of_zero
#print axioms constant_exchange

end LeanProofs.IPRA.Foundations.PermutationIncidence
