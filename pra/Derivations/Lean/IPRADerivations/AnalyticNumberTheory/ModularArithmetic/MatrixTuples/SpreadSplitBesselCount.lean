import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselFactorization
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRange

/-! # Exact cardinality of the Bessel samples

Use quotient and remainder to rank pairs of a middle tuple and a
strictly upper tuple. The two-sided inverse identifies this interval
with the enumeration actually used for translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel_spec sel_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count)
open Simultaneous.Samples (pick subst_pick)
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (field subst_field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k : PTm n}

def sampleRank : PTm 2 :=
  let q := fstT (fstT (var 1))
  let f := sndT (sndT (fstT (var 1)))
  let r := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let M := pw q (upper r k*f)
  count keep (assemble q r k f (quo (var 0) M) (rem (var 0) M)) (var 1)

def sampleRead : PTm 2 :=
  let q := fstT (fstT (var 1))
  let f := sndT (sndT (fstT (var 1)))
  let r := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let g := pick keep q (dimension r k) f (var 1) (var 0)
  middleRank q r k f g * pw q (upper r k*f) + upperSlot q r k f g

theorem sampleRank_at (q r k f i : PTm n) :
    let M := pw q (upper r k*f)
    Γ ⊢[PRAAx] inst2 sampleRank i (params q r k f) ≐
      count keep (assemble q r k f (quo i M) (rem i M)) (params q r k f) := by
  dsimp only
  ipra_eval [sampleRank,params,Tuple.Fixed.params,Tuple.args,subst_count,subst_assemble,
    subst_upper,quo,rem,pw,subst_ap2]

theorem sampleRead_at (q r k f i : PTm n) :
    let g := pick keep q (dimension r k) f (params q r k f) i
    Γ ⊢[PRAAx] inst2 sampleRead i (params q r k f) ≐
      middleRank q r k f g * pw q (upper r k*f) + upperSlot q r k f g := by
  dsimp only
  ipra_eval [sampleRead,params,Tuple.Fixed.params,Tuple.args,subst_middleRank,subst_upperSlot,
    subst_pick,subst_dimension,subst_upper,pw,subst_ap2]

theorem size_eq (f : PTm n) (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] size q r k f ≐ Tuple.total q k f * pw q (upper r k*f) := by
  refine Combinatorics.FiniteRetraction.size_eq
    (F := sampleRead) (G := sampleRank) (R := sampleRank) (S := sampleRead)
    (x := params q r k f) (y := params q r k f) ?_ ?_
  · unfold embeds
    ipra_enter [hi] with [e,hk] using [subst_field,subst_params,subst_size,subst_inst2,
      subst_dimension,subst_upper,Tuple.subst_total,pw,subst_ap2]
    ipra_rw [sampleRead_at,sampleRank_at] using [subst_inst2]
    have t := sel_spec keep hi
    have h := decompose e hk (.andI t.andE₁ t.andE₂.andE₁)
    have u := h.andE₂.andE₁
    let m := middleRank (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift f)
      (pick keep (Syn.shift q) (dimension (Syn.shift r) (Syn.shift k)) (Syn.shift f)
        (params (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift f)) (var 0))
    have qr := BlockSum.qr_block (i := m)
      (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) u)) u
    refine .andI (Order.mul_add_lt_mul h.andE₁ u) ?_
    unfold pick
    ipra_rw [qr.andE₁,qr.andE₂,h.andE₂.andE₂] using [subst_count,subst_assemble]
    exact t.andE₂.andE₂
  · unfold embeds
    ipra_enter [hi] with [e,hk] using [subst_field,subst_params,subst_size,subst_inst2,
      subst_dimension,subst_upper,Tuple.subst_total,pw,subst_ap2]
    ipra_rw [sampleRank_at,sampleRead_at] using [subst_inst2]
    have nz := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two e.andE₁)
      (upper (Syn.shift r) (Syn.shift k) * Syn.shift f))
    have j := Division.quo_lt_of_lt_mul nz (lt_congr (.eqRefl _) (mul_comm _ _) hi)
    have qr := div_mod_at (x := var 0) nz
    have h := assemble_spec e hk j qr.andE₂
    have a := h.andE₁
    refine .andI (rank_lt_size keep a.andE₁ a.andE₂) ?_
    unfold pick count
    ipra_rw [sel_rank keep a.andE₁ a.andE₂] using [subst_middleRank,subst_upperSlot]
    exact (congrAdd (congrMul h.andE₂.andE₁ (.eqRefl _)) h.andE₂.andE₂).eqTrans
      ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm)

theorem length_eq (f : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] size q r k f * size p r k f ≐
      SpreadLinkFilling.bessel q p k f r (Tuple.total q k f * Tuple.total p k f) := by
  refine (congrMul (size_eq f hq hk) (size_eq f hp hk)).eqTrans ?_
  unfold SpreadLinkFilling.bessel SpreadLinkRatio.unipotent upper
  ipra_pow_eq

#print axioms size_eq
#print axioms length_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
