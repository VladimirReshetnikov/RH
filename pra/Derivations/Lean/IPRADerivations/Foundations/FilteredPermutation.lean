import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FilteredPartition
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Separating a filtered list into two consecutive blocks

Among the entries retained by K, list those passing F first, followed by
those failing F. Both blocks preserve the original order. Their concatenation
and the rank in the corresponding block give inverse tables, including
when one or both blocks are empty. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedReflection (sgB)
open FilteredEnumerationCode (sel_congr subst_sel)
open MasterCertificate (entry entry_congr subst_entry sequence sequence_length subst_sequence)
open PermutationTables (siteMap sitePermutation)
open SequenceComposition (append append_left append_right subst_append length)
open FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j u : PTm n}

private def subRanks (K L : PTm 2) (N x z : PTm n) :=
  let body : PTm 2 := rank K (sel L (var 0) (fstT (var 1)) (sndT (sndT (var 1))))
    (fstT (sndT (var 1)))
  sequence body (rank L N z) (pairT N (pairT x z))

private theorem subRanks_at (K L : PTm 2) (N x z : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank L N z)) :
    Γ ⊢[PRAAx] entry (subRanks K L N x z) i ≐ rank K (sel L i N z) x := by
  ipra_seq hi [rank,subst_sel]

private theorem subRanks_length (K L : PTm 2) (N x z : PTm n) :
    Γ ⊢[PRAAx] length (subRanks K L N x z) ≐ rank L N z :=
  sequence_length _ _ _

/-- The original ranks in the new block order. -/
def groupedToRank (K F : PTm 2) (N x y : PTm n) :=
  append (subRanks K (keepNonzero K F) N x (pairT x y))
    (subRanks K (keepZero K F) N x (pairT x y))

ipra_subst groupedToRank [subst_append,subRanks,subst_sequence,rank]

private def position (K F : PTm 2) (N x y u : PTm n) :=
  let z := pairT x y
  let b := inst2 F u y
  sg b * rank (keepNonzero K F) u z +
    eqb b zero * (rank (keepNonzero K F) N z + rank (keepZero K F) u z)

/-- The position of each retained entry in the new order. -/
def rankToGrouped (K F : PTm 2) (N x y : PTm n) :=
  let P := fstT (var 1 : PTm 2)
  let a := fstT (sndT (var 1 : PTm 2))
  let b := sndT (sndT (var 1 : PTm 2))
  sequence (position K F P a b (sel K (var 0) P a)) (rank K N x) (pairT N (pairT x y))

ipra_subst rankToGrouped [subst_sequence,rank]

private theorem rankToGrouped_at (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank K N x)) :
    Γ ⊢[PRAAx] entry (rankToGrouped K F N x y) i ≐ position K F N x y (sel K i N x) := by
  ipra_seq hi [position,rank,sg,subst_eqb,subst_inst2,subst_sel]

private theorem position_nonzero (K F : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 F u y ≐ zero)) :
    Γ ⊢[PRAAx] position K F N x y u ≐ rank (keepNonzero K F) u (pairT x y) :=
  (congrAdd (congrMul (sg_of_ne h) (.eqRefl _)) (mul_eq_zero_of_left (eqb_of_ne h))).eqTrans
    ((add_zero _).eqTrans (one_mul _))

private theorem position_zero (K F : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] inst2 F u y ≐ zero) :
    Γ ⊢[PRAAx] position K F N x y u ≐
      rank (keepNonzero K F) N (pairT x y) + rank (keepZero K F) u (pairT x y) :=
  (congrAdd (mul_eq_zero_of_left ((Common.congrSg h).eqTrans sg_zero))
    (congrMul (eqb_of_eq h) (.eqRefl _))).eqTrans ((zero_add _).eqTrans (one_mul _))

private theorem first_rank (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] entry (groupedToRank K F N x y) i ≐
      rank K (sel (keepNonzero K F) i N (pairT x y)) x :=
  (append_left (lt_congr (.eqRefl _) (subRanks_length _ _ _ _ _).eqSymm hi)).eqTrans
    (subRanks_at _ _ _ _ _ hi)

private theorem second_rank (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepZero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] entry (groupedToRank K F N x y) (rank (keepNonzero K F) N (pairT x y) + i) ≐
      rank K (sel (keepZero K F) i N (pairT x y)) x := by
  have a := subRanks_length (Γ := Γ) K (keepNonzero K F) N x (pairT x y)
  have b := subRanks_length (Γ := Γ) K (keepZero K F) N x (pairT x y)
  exact (entry_congr (.eqRefl _) (congrAdd a.eqSymm (.eqRefl _))).eqTrans
    ((append_right (lt_congr (.eqRefl _) b.eqSymm hi)).eqTrans (subRanks_at _ _ _ _ _ hi))

theorem grouped_nonzero (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] sel K (entry (groupedToRank K F N x y) i) N x ≐
      sel (keepNonzero K F) i N (pairT x y) := by
  have s := sel_spec _ hi
  exact (sel_congr K (first_rank K F N x y hi) (.eqRefl _) (.eqRefl _)).eqTrans
    (sel_rank K s.andE₁ (of_keepNonzero s.andE₂.andE₁).andE₁)

theorem grouped_zero (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepZero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] sel K (entry (groupedToRank K F N x y)
      (rank (keepNonzero K F) N (pairT x y) + i)) N x ≐ sel (keepZero K F) i N (pairT x y) := by
  have s := sel_spec _ hi
  exact (sel_congr K (second_rank K F N x y hi) (.eqRefl _) (.eqRefl _)).eqTrans
    (sel_rank K s.andE₁ (of_keepZero s.andE₂.andE₁).andE₁)

theorem size_split (K F : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] rank K N x ≐
      rank (keepNonzero K F) N (pairT x y) + rank (keepZero K F) N (pairT x y) :=
  (rank_partition K F N x y).eqTrans (add_comm _ _)

private def paired (K F : PTm 2) (N x y i j : PTm n) :=
  lt i (rank K N x) ⋏ lt j (rank K N x) ⋏
    (entry (groupedToRank K F N x y) i ≐ j) ⋏ entry (rankToGrouped K F N x y) j ≐ i

private theorem pair_of_position (K F : PTm 2) (N x y : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) (hk : Γ ⊢[PRAAx] neg (inst2 K u x ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (rank K N x))
    (read : Γ ⊢[PRAAx] entry (groupedToRank K F N x y) i ≐ rank K u x)
    (pos : Γ ⊢[PRAAx] position K F N x y u ≐ i) :
    Γ ⊢[PRAAx] paired K F N x y i (rank K u x) := by
  have hr := rank_lt_size K hu hk
  refine .andI hi (.andI hr (.andI read ((rankToGrouped_at K F N x y hr).eqTrans ?_)))
  ipra_rw [sel_rank K hu hk] using [position,rank,sg,subst_inst2,subst_eqb]
  exact pos

private theorem first_pair (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] paired K F N x y i (rank K (sel (keepNonzero K F) i N (pairT x y)) x) := by
  have s := sel_spec _ hi
  have a := of_keepNonzero s.andE₂.andE₁
  exact pair_of_position K F N x y s.andE₁ a.andE₁
    (lt_congr (.eqRefl _) (size_split K F N x y).eqSymm (Order.lt_add_right _ hi))
    (first_rank K F N x y hi) ((position_nonzero K F N x y a.andE₂).eqTrans s.andE₂.andE₂)

private theorem second_pair (K F : PTm 2) (N x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (rank (keepZero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] paired K F N x y (rank (keepNonzero K F) N (pairT x y) + i)
      (rank K (sel (keepZero K F) i N (pairT x y)) x) := by
  have s := sel_spec _ hi
  have a := of_keepZero s.andE₂.andE₁
  exact pair_of_position K F N x y s.andE₁ a.andE₁
    (lt_congr (.eqRefl _) (size_split K F N x y).eqSymm (Order.add_lt_add_left _ hi))
    (second_rank K F N x y hi)
    ((position_zero K F N x y a.andE₂).eqTrans (congrAdd (.eqRefl _) s.andE₂.andE₂))

private theorem forward_pair {K F : PTm 2} {N x y : PTm n}
    (p : Γ ⊢[PRAAx] paired K F N x y i j) (e : Γ ⊢[PRAAx] u ≐ i) :
    let r := entry (groupedToRank K F N x y) u
    Γ ⊢[PRAAx] lt r (rank K N x) ⋏ entry (rankToGrouped K F N x y) r ≐ u := by
  have a := (entry_congr (.eqRefl (groupedToRank K F N x y)) e).eqTrans p.andE₂.andE₂.andE₁
  exact .andI (lt_congr a.eqSymm (.eqRefl _) p.andE₂.andE₁)
    ((entry_congr (.eqRefl _) a).eqTrans (p.andE₂.andE₂.andE₂.eqTrans e.eqSymm))

private theorem backward_pair {K F : PTm 2} {N x y : PTm n}
    (p : Γ ⊢[PRAAx] paired K F N x y i j) (e : Γ ⊢[PRAAx] j ≐ u) :
    let r := entry (rankToGrouped K F N x y) u
    Γ ⊢[PRAAx] lt r (rank K N x) ⋏ entry (groupedToRank K F N x y) r ≐ u := by
  have a := (entry_congr (.eqRefl (rankToGrouped K F N x y)) e.eqSymm).eqTrans p.andE₂.andE₂.andE₂
  exact .andI (lt_congr a.eqSymm (.eqRefl _) p.andE₁)
    ((entry_congr (.eqRefl _) a).eqTrans (p.andE₂.andE₂.andE₁.eqTrans e))

theorem grouped_permutation (K F : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] sitePermutation (groupedToRank K F N x y) (rankToGrouped K F N x y)
      (rank K N x) := by
  unfold sitePermutation siteMap
  refine .andI ?_ ?_
  · ipra_enter [hi] using [subst_groupedToRank,subst_rankToGrouped,rank,subst_entry]
    ipra_scope i sh Δ shifting [N,x,y]
    ipra_cases lt_or_le i (rank (keepNonzero K F) N' (pairT x' y')) as [first,last] with [hi]
    · exact forward_pair (first_pair K F N' x' y' first) (.eqRefl _)
    · have small := Order.monus_lt_of_le_of_lt_add last
        (lt_congr (.eqRefl _) (size_split K F N' x' y') hi)
      exact forward_pair (second_pair K F N' x' y' small) (eq_add_of_le last)
  · ipra_enter [hi] using [subst_groupedToRank,subst_rankToGrouped,rank,subst_entry]
    ipra_scope i sh Δ shifting [N,x,y]
    have s := sel_spec K hi
    ipra_cases eq_or_ne (inst2 F (sel K i N' x') y') zero as [off,on] with [s]
    · have kept := keepZero_of s.andE₂.andE₁ off
      exact backward_pair (second_pair K F N' x' y' (rank_lt_size _ s.andE₁ kept))
        ((congrAp2 (sumF (sgB K)) (sel_rank _ s.andE₁ kept) (.eqRefl _)).eqTrans s.andE₂.andE₂)
    · have kept := keepNonzero_of s.andE₂.andE₁ on
      exact backward_pair (first_pair K F N' x' y' (rank_lt_size _ s.andE₁ kept))
        ((congrAp2 (sumF (sgB K)) (sel_rank _ s.andE₁ kept) (.eqRefl _)).eqTrans s.andE₂.andE₂)

#print axioms size_split
#print axioms pair_of_position
#print axioms first_pair
#print axioms second_pair
#print axioms forward_pair
#print axioms backward_pair
#print axioms grouped_permutation

#print axioms subst_groupedToRank
#print axioms subst_rankToGrouped
#print axioms grouped_nonzero
#print axioms grouped_zero

end LeanProofs.IPRA.Foundations.FilteredEnumeration
