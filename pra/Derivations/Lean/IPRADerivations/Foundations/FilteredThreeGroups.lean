import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FilteredPermutation
import IPRADerivations.Foundations.PermutationComposition
import IPRADerivations.Foundations.PermutationPrefix

/-! # Three consecutive groups of a filtered list

First collect the entries passing the first test. Apply the second
test only to the remaining entries. Both passes preserve the order
within each group. The three selection formulas include the
offsets of the middle and last groups. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open FilteredEnumerationCode (sel_congr)
open MasterCertificate (entry entry_congr)
open PermutationTables (compose compose_at sitePermutation prefixTable prefix_first prefix_last
  prefix_permutation site_permutation_compose site_map_at subst_sitePermutation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i : PTm n}

theorem permutation_size {A B N M : PTm n} (eq : Γ ⊢[PRAAx] N ≐ M)
    (h : Γ ⊢[PRAAx] sitePermutation A B N) : Γ ⊢[PRAAx] sitePermutation A B M := by
  ipra_rw [eq.eqSymm] using [subst_sitePermutation]
  exact h

variable (K F G : PTm 2) (N x y z : PTm n)

def threeToRank :=
  let p := rank (keepNonzero K F) N (pairT x y)
  let m := rank (keepZero K F) N (pairT x y)
  let tail := groupedToRank (keepZero K F) G N (pairT x y) z
  compose (groupedToRank K F N x y) (prefixTable p m tail) (rank K N x)

def rankToThree :=
  let p := rank (keepNonzero K F) N (pairT x y)
  let m := rank (keepZero K F) N (pairT x y)
  let tail := rankToGrouped (keepZero K F) G N (pairT x y) z
  compose (prefixTable p m tail) (rankToGrouped K F N x y) (rank K N x)

theorem three_permutation :
    Γ ⊢[PRAAx] sitePermutation (threeToRank K F G N x y z) (rankToThree K F G N x y z) (rank K N x) :=
  site_permutation_compose (grouped_permutation K F N x y)
    (permutation_size (size_split K F N x y).eqSymm
      (prefix_permutation _ (grouped_permutation (keepZero K F) G N (pairT x y) z)))

def threeLabel (i : PTm n) := sel K (entry (threeToRank K F G N x y z) i) N x

theorem three_first (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] threeLabel K F G N x y z i ≐ sel (keepNonzero K F) i N (pairT x y) := by
  let p := rank (keepNonzero K F) N (pairT x y)
  let m := rank (keepZero K F) N (pairT x y)
  let tail := groupedToRank (keepZero K F) G N (pairT x y) z
  have h := lt_congr (.eqRefl _) (size_split K F N x y).eqSymm (Order.lt_add_right m hi)
  have eq := (compose_at (groupedToRank K F N x y) (prefixTable p m tail) h).eqTrans
    (entry_congr (.eqRefl _) (prefix_first m tail hi))
  exact (sel_congr K eq (.eqRefl N) (.eqRefl x)).eqTrans (grouped_nonzero K F N x y hi)

theorem three_tail (hi : Γ ⊢[PRAAx] lt i (rank (keepZero K F) N (pairT x y))) :
    let p := rank (keepNonzero K F) N (pairT x y)
    let tail := groupedToRank (keepZero K F) G N (pairT x y) z
    Γ ⊢[PRAAx] threeLabel K F G N x y z (p+i) ≐ sel (keepZero K F) (entry tail i) N (pairT x y) := by
  intro p tail
  let m := rank (keepZero K F) N (pairT x y)
  have h := lt_congr (.eqRefl _) (size_split K F N x y).eqSymm (Order.add_lt_add_left p hi)
  have eq := (compose_at (groupedToRank K F N x y) (prefixTable p m tail) h).eqTrans
    (entry_congr (.eqRefl _) (prefix_last p tail hi))
  have valid := site_map_at _ _ _ _ (grouped_permutation (keepZero K F) G N (pairT x y) z).andE₁ hi
  exact (sel_congr K eq (.eqRefl N) (.eqRefl x)).eqTrans (grouped_zero K F N x y valid.andE₁)

theorem three_middle (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero (keepZero K F) G) N (pairT (pairT x y) z))) :
    let p := rank (keepNonzero K F) N (pairT x y)
    Γ ⊢[PRAAx] threeLabel K F G N x y z (p+i) ≐
      sel (keepNonzero (keepZero K F) G) i N (pairT (pairT x y) z) := by
  have h := lt_congr (.eqRefl _) (size_split (keepZero K F) G N (pairT x y) z).eqSymm (Order.lt_add_right _ hi)
  exact (three_tail K F G N x y z h).eqTrans (grouped_nonzero (keepZero K F) G N (pairT x y) z hi)

theorem three_last (hi : Γ ⊢[PRAAx] lt i (rank (keepZero (keepZero K F) G) N (pairT (pairT x y) z))) :
    let p := rank (keepNonzero K F) N (pairT x y)
    let q := rank (keepNonzero (keepZero K F) G) N (pairT (pairT x y) z)
    Γ ⊢[PRAAx] threeLabel K F G N x y z (p+(q+i)) ≐
      sel (keepZero (keepZero K F) G) i N (pairT (pairT x y) z) := by
  have h := lt_congr (.eqRefl _) (size_split (keepZero K F) G N (pairT x y) z).eqSymm (Order.add_lt_add_left _ hi)
  exact (three_tail K F G N x y z h).eqTrans (grouped_zero (keepZero K F) G N (pairT x y) z hi)

#print axioms permutation_size
#print axioms three_permutation
#print axioms three_first
#print axioms three_tail
#print axioms three_middle
#print axioms three_last

end LeanProofs.IPRA.Foundations.FilteredEnumeration
