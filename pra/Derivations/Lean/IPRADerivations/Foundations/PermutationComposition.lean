import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Foundations.SequenceEvaluation

/-! # Composition of permutations given by lookup tables

Read the inner table first. A left inverse for each factor gives a
left inverse for the composite by reversing the order of the tables. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationTables

open_ipra
open MasterCertificate (entry entry_congr subst_entry sequence subst_sequence)
open SequenceEvaluation (applyEntry map_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D N i : PTm n}

def compose (A C N : PTm n) := sequence (applyEntry (entry (var 1) (var 0))) N (pairT C A)

ipra_subst compose [subst_sequence]

theorem compose_at (A C : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (compose A C N) i ≐ entry A (entry C i) := by
  refine (map_at _ C A i N hi).eqTrans ?_
  ipra_eval [subst_entry]

theorem site_map_compose (outer : Γ ⊢[PRAAx] siteMap A B N) (inner : Γ ⊢[PRAAx] siteMap C D N) :
    Γ ⊢[PRAAx] siteMap (compose A C N) (compose D B N) N := by
  unfold siteMap
  ipra_enter [hi] with [outer,inner] using [subst_siteMap,subst_compose,subst_entry]
  have y := site_map_at _ _ _ _ inner hi
  have z := site_map_at _ _ _ _ outer y.andE₁
  have forward := compose_at (Syn.shift A) (Syn.shift C) hi
  refine .andI (lt_congr forward.eqSymm (.eqRefl _) z.andE₁) ?_
  exact (entry_congr (.eqRefl _) forward).eqTrans ((compose_at _ _ z.andE₁).eqTrans
    ((entry_congr (.eqRefl _) z.andE₂).eqTrans y.andE₂))

theorem site_permutation_compose (outer : Γ ⊢[PRAAx] sitePermutation A B N)
    (inner : Γ ⊢[PRAAx] sitePermutation C D N) :
    Γ ⊢[PRAAx] sitePermutation (compose A C N) (compose D B N) N :=
  .andI (site_map_compose outer.andE₁ inner.andE₁) (site_map_compose inner.andE₂ outer.andE₂)

#print axioms subst_compose
#print axioms compose_at
#print axioms site_map_compose
#print axioms site_permutation_compose

end LeanProofs.IPRA.Foundations.PermutationTables
