import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentSlot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTupleValid
import IPRADerivations.Foundations.FilteredRankTransport

/-! # Counting the strictly upper block tuples

The layout index is a coordinate on the entire pure subgroup.
Ranking these tuples in the filtered enumeration and reading back
their slots gives embeddings in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_eq)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel_spec sel_rank
  included rank_le_of_included)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count)
open Simultaneous.Samples (pick subst_pick)
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (field subst_field affine subst_affine valid_of_belongs)
open SpreadSplit.Dilation (block slot subst_block subst_slot at_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i g : PTm n}

def pureSize (q r k f : PTm n) :=
  Simultaneous.Samples.size pureKeep q (dimension r k) f (params q r k f)

def pureIndex (q r k f i : PTm n) :=
  Tuple.index q (dimension r k) f (affine q (dimension r k) f (block q r k f i))

def pureSlot (q r k f g : PTm n) := slot q r k f (Tuple.code q (dimension r k) f g)

ipra_subst pureSize [Simultaneous.Samples.subst_size,subst_dimension,subst_params]
ipra_subst pureIndex [Tuple.subst_index,subst_affine,subst_dimension,subst_block]
ipra_subst pureSlot [subst_slot,Tuple.subst_code,subst_dimension]

theorem pureIndex_spec (h : Γ ⊢[PRAAx] field q (dimension r k))
    (hi : Γ ⊢[PRAAx] lt i (pw q (upper r k*f))) :
    let g := pureIndex q r k f i
    Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f) ⋏ pure q r k f g ⋏ pureSlot q r k f g ≐ i := by
  intro g
  have u := layout_belongs blockDigits q (dimension r k) f _ _ _ h (blocks_triangular r k f) hi
  have v := valid_of_belongs h.andE₁ h.andE₂.andE₁ u
  have read := Tuple.code_index h.andE₁ v
  have e : Γ ⊢[PRAAx] pureSlot q r k f g ≐ i := by
    unfold pureSlot g pureIndex block
    ipra_rw [read] using [subst_slot]
    exact locate_image _ _ _ _ _ _ _ _ h.andE₁ (block_addresses _ _ _) hi
  exact .andI (Tuple.index_lt h.andE₁ v) (.andI
    (pure_of_slot h.andE₁ (lt_congr e.eqSymm (.eqRefl _) hi)) e)

theorem pureIndex_slot (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (h : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] pureIndex q r k f (pureSlot q r k f g) ≐ g := by
  unfold pureIndex pureSlot
  ipra_rw [at_slot _ _ _ _ _ (slot_of_pure hq hg h)] using [Tuple.subst_index]
  exact Tuple.index_code hg

def pureRank : PTm 2 :=
  let q := fstT (fstT (var 1))
  let f := sndT (sndT (fstT (var 1)))
  let r := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  count pureKeep (pureIndex q r k f (var 0)) (var 1)

def pureRead : PTm 2 :=
  let q := fstT (fstT (var 1))
  let f := sndT (sndT (fstT (var 1)))
  let r := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  pureSlot q r k f (pick pureKeep q (dimension r k) f (var 1) (var 0))

theorem pureRank_at (q r k f i : PTm n) :
    Γ ⊢[PRAAx] inst2 pureRank i (params q r k f) ≐
      count pureKeep (pureIndex q r k f i) (params q r k f) := by
  ipra_eval [pureRank,params,Tuple.Fixed.params,Tuple.args,subst_count,subst_pureIndex]

theorem pureRead_at (q r k f i : PTm n) :
    Γ ⊢[PRAAx] inst2 pureRead i (params q r k f) ≐
      pureSlot q r k f (pick pureKeep q (dimension r k) f (params q r k f) i) := by
  ipra_eval [pureRead,params,Tuple.Fixed.params,Tuple.args,subst_pureSlot,subst_pick,subst_dimension]

theorem pureSize_eq (f : PTm n) (h : Γ ⊢[PRAAx] field q (dimension r k)) :
    Γ ⊢[PRAAx] pureSize q r k f ≐ pw q (upper r k*f) := by
  refine size_eq (F := pureRead) (G := pureRank) (R := pureRank) (S := pureRead)
    (x := params q r k f) (y := params q r k f) ?_ ?_
  · unfold embeds
    ipra_enter [hi] with [h] using [subst_field,subst_params,subst_pureSize,subst_inst2,
      subst_dimension,subst_upper,pw,subst_ap2]
    ipra_rw [pureRead_at,pureRank_at] using [subst_inst2]
    have pick := sel_spec pureKeep hi
    have keep : _ ⊢[PRAAx] pure _ _ _ _ _ := pick.andE₂.andE₁
    refine .andI (slot_of_pure h.andE₁ pick.andE₁ keep) ?_
    unfold Simultaneous.Samples.pick
    ipra_rw [pureIndex_slot h.andE₁ pick.andE₁ keep] using [subst_count]
    exact pick.andE₂.andE₂
  · unfold embeds
    ipra_enter [hi] with [h] using [subst_field,subst_params,subst_pureSize,subst_inst2,
      subst_dimension,subst_upper,pw,subst_ap2]
    ipra_rw [pureRank_at,pureRead_at] using [subst_inst2]
    have a := pureIndex_spec h hi
    have keep := a.andE₂.andE₁
    unfold pure at keep
    refine .andI (rank_lt_size pureKeep a.andE₁ keep) ?_
    unfold pick count
    ipra_rw [sel_rank pureKeep a.andE₁ keep] using [subst_pureSlot]
    exact a.andE₂.andE₂

theorem size_lower (f : PTm n) (h : Γ ⊢[PRAAx] field q (dimension r k)) :
    Γ ⊢[PRAAx] le (pw q (upper r k*f)) (size q r k f) := by
  refine le_congr (pureSize_eq f h) (.eqRefl _) (rank_le_of_included ?_ (le_refl _))
  unfold included
  ipra_enter [_hi,a] with [h] using [subst_field,subst_dimension,subst_params,subst_inst2,
    Tuple.subst_total]
  exact keep_of_pure h.andE₁ a

#print axioms pureIndex_spec
#print axioms pureSize_eq
#print axioms size_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
