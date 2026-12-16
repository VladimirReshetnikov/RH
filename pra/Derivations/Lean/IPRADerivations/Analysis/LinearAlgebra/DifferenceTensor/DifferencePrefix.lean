import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedAxis

/-! # Inverting one transposed grid difference

Read each line in the outermost direction, take its nonempty
proper prefix sums, and store the coefficients in row order.
No division of the signed entries is involved. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open LeanProofs.IPRA.BlockSum (qr_block)
open SpreadRamifiedArray (unpack pack unpack_at transform subst_transform)
open SpreadRamifiedTensor (edge slot mask difference val_congr inactive subst_val subst_sum subst_slot subst_edge)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def partialLine (z K j x i : PTm n) := body.sum i (key (succ z) K zero j x)
ipra_subst partialLine

private def prefixAt (u y : PTm n) :=
  let z := fstT y
  partialLine z (fstT (sndT y)) (quo u z) (sndT (sndT y)) (succ (rem u z))
ipra_subst prefixAt

private def coefficients : ZB :=
  let v := prefixAt (var 0 : PTm 2) (var 1)
  ⟨v.pos,v.neg⟩

def peel (K z x : PTm n) := sequence (pack coefficients) (K*z) (pairT z (pairT K x))
ipra_subst peel

theorem peel_at (K z x j i : PTm n)
    (hz : Γ ⊢[PRAAx] le one z) (hj : Γ ⊢[PRAAx] lt j K) (hi : Γ ⊢[PRAAx] lt i z) :
    ZT.toZ Γ (unpack.val (j*z+i) (peel K z x)) =
      ZT.toZ Γ (partialLine z K j x (succ i)) := by
  let y := pairT z (pairT K x)
  refine (unpack_at coefficients _ _ _ y (sequence_decode _ (Order.mul_add_lt_mul hj hi))).trans ?_
  change ZT.toZ Γ (ZT.subst ![j*z+i,y] (prefixAt (var 0 : PTm 2) (var 1))) = _
  rw [subst_prefixAt]
  change ZT.toZ Γ (prefixAt (j*z+i) y) = _
  have qr := qr_block (i := j) (Common.pos_of_one_le hz) hi
  have addr : Γ ⊢[PRAAx] key (succ (fstT y)) (fstT (sndT y)) zero
      (quo (j*z+i) (fstT y)) (sndT (sndT y)) ≐ key (succ z) K zero j x := by
    unfold y
    ipra_rw* [fst_pair,snd_pair,qr.andE₁] using [subst_key]
  have endAt := congrSucc ((congrAp2 remF (.eqRefl (j*z+i)) (fst_pair z (pairT K x))).eqTrans qr.andE₂)
  have h := val_congr (SpreadRamifiedDifference.primitive body) endAt addr
  rw [SpreadRamifiedDifference.primitive_at,SpreadRamifiedDifference.primitive_at] at h
  exact h

theorem edge_zero_index (z : PTm n) (u : ZT n) : ZT.toZ Γ (edge z zero u) = 0 := by
  have e : Γ ⊢[PRAAx] mask z zero ≐ zero := by
    unfold mask
    ipra_rw [sg_zero,zero_mul]
  rw [edge,ZT.toZ_mul,ZT.toZ_ofNat,natEq e]
  simp

theorem active (z i : PTm n) (u : ZT n) (hi : Γ ⊢[PRAAx] lt i z) :
    ZT.toZ Γ (edge z (succ i) u) = ZT.toZ Γ u := by
  have e : Γ ⊢[PRAAx] mask z (succ i) ≐ one := by
    unfold mask
    ipra_rw [sg_succ,pred_succ,Common.sg_of_one_le (Common.one_le_monus_of_lt i z hi),one_mul]
  rw [edge,ZT.toZ_mul,ZT.toZ_ofNat,natEq e]
  simp

theorem partial_edge (K z x j i : PTm n)
    (hz : Γ ⊢[PRAAx] le one z) (hj : Γ ⊢[PRAAx] lt j K)
    (hi : Γ ⊢[PRAAx] le i (succ z)) (h : Γ ⊢[PRAAx] zeroLine (succ z) K zero j x) :
    Γ ⊢[PRAAx] ZT.eq (edge z i (unpack.val (slot z j i) (peel K z x))) (partialLine z K j x i) := by
  ipra_cases (lt_or_eq_of_le hi) as [lt,last] with [hz,hj,h]
  · ipra_cases (zero_or_succ i) as [first,step] with [hz,hj,lt]
    · ipra_rw [first] using [ZT.eq,subst_edge,subst_slot,subst_val,subst_partialLine]
      apply ZT.derive
      rw [edge_zero_index,partialLine,ZB.toZ_sum_zero]
    · have fit := le_congr step (.eqRefl _) (Order.le_of_lt_succ lt)
      have e : Γ ⊢[PRAAx] slot z j (succ (pred i)) ≐ j*z+pred i := congrAdd (.eqRefl _) (pred_succ _)
      ipra_rw [step,e.wk.wk] using [ZT.eq,subst_edge,subst_slot,subst_val,subst_partialLine]
      apply ZT.derive
      rw [active _ _ _ fit,peel_at _ _ _ _ _ hz hj fit]
  · ipra_rw [last] using [ZT.eq,subst_edge,subst_slot,subst_val,subst_partialLine]
    apply ZT.derive
    rw [inactive _ _ _ (le_congr (.eqRefl _) (pred_succ z).eqSymm (le_refl _))]
    exact (ZT.toZ_eq h).trans (by simp) |>.symm

theorem restore (K z x j i : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hz : Γ ⊢[PRAAx] le one z)
    (hj : Γ ⊢[PRAAx] lt j K) (hi : Γ ⊢[PRAAx] lt i (succ z))
    (h : Γ ⊢[PRAAx] vanishes (succ z) K one x) :
    Γ ⊢[PRAAx] ZT.eq (unpack.val (i*K+j) (transform K z (peel K z x))) (unpack.val (i*K+j) x) := by
  have v := read _ _ _ zero j _ h (le_refl one) hj
  apply ZT.derive
  rw [difference _ _ _ _ _ hK hi hj,ZT.toZ_eq (partial_edge K z x j (succ i) hz hj hi v),
    ZT.toZ_eq (partial_edge K z x j i hz hj (le_of_lt hi) v),partialLine,partialLine,
    ZB.toZ_sum_succ,body_at]
  rw [val_congr unpack (show Γ ⊢[PRAAx] index (succ z) K zero j i ≐ i*K+j by
    unfold index
    ipra_ring) (.eqRefl x)]
  ring

#print axioms restore

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
