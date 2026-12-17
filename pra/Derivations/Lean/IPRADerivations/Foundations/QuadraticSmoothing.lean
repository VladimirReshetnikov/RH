import IPRADerivations.Foundations.PositiveSquareSum
import IPRADerivations.Foundations.SignedSums

/-! # Quadratic weights and the contribution of positive squares to a signed sum -/

namespace LeanProofs.IPRA.Foundations.QuadraticSmoothing

open_ipra exports
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open PositiveSquareSum (positiveSquareBody inst_positive_square)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n

/-- The numerator `(X ∸ n)^2` of the quadratic smoothing weight, with parameter `⟨X,z⟩`. -/
def smoothingWeightBody : PTm 2 := square (monus (fstT (var 1)) (var 0))

theorem smoothing_weight_at (n X z : PTm k) :
    Γ ⊢[PRAAx] inst2 smoothingWeightBody n (pairT X z) ≐ square (monus X n) := by
  simp only [smoothingWeightBody, square, inst2, PTm.subst_mul, PTm.subst_monus,
    subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have he := congrMonus (fst_pair (Γ := Γ) X z) (.eqRefl n)
  exact congrMul he he

private def smoothedPart (f : PTm 2) : PTm 2 :=
  (sg (var 0) * smoothingWeightBody) * LeanProofs.IPRA.sndB f

/-- The signed divisor sum multiplied termwise by the quadratic numerator. The zero index is excluded. -/
def smoothedDivisorBody (b : ZB) : ZB := ⟨smoothedPart b.pos, smoothedPart b.neg⟩

private theorem inst_smoothed_part (f : PTm 2) (i x : PTm k) :
    inst2 (smoothedPart f) i x = (sg i * inst2 smoothingWeightBody i x) * inst2 f i (sndT x) := by
  have h : Syn.subst ![i, x] (sg (var 0)) = sg i := by simp [Signum.sg]
  unfold smoothedPart
  change Syn.subst ![i, x] ((sg (var 0) * smoothingWeightBody) * LeanProofs.IPRA.sndB f) = _
  rw [PTm.subst_mul, PTm.subst_mul, h]
  exact congrArg ((sg i * inst2 smoothingWeightBody i x) * ·) (LeanProofs.IPRA.inst2_sndB f i x)

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem toZ_smoothed_at (b : ZB) (i X z : PTm k) :
    ZT.toZ Γ ((smoothedDivisorBody b).val i (pairT X z)) =
      𝔞 (sg i) * 𝔞 (inst2 smoothingWeightBody i (pairT X z)) * ZT.toZ Γ (b.val i z) := by
  simp only [ZB.toZ_val, smoothedDivisorBody, inst_smoothed_part, Q.mk_mul, map_mul,
    natEq (congrInst2 b.pos (.eqRefl i) (snd_pair X z)),
    natEq (congrInst2 b.neg (.eqRefl i) (snd_pair X z))]
  ring

theorem smoothed_divisor_at (b : ZB) (n X z : PTm k) :
    Γ ⊢[PRAAx] ZT.eq ((smoothedDivisorBody b).val n (pairT X z))
      (ZT.ofNat (sg n * square (monus X n)) * b.val n z) := by
  apply ZT.derive
  rw [toZ_smoothed_at, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq (smoothing_weight_at n X z)]

private theorem toZ_square_mask (i x : PTm k) :
    ZT.toZ Γ ((ZB.ofNat (positiveSquareBody smoothingWeightBody)).val i x) =
      𝔞 (sg i) * 𝔞 (inst2 smoothingWeightBody i x) * 𝔞 (eqb i (square (isqrt i))) := by
  have h : inst2 (zero : PTm 2) i x = zero := by simp [inst2]
  simp only [ZB.toZ_val, ZB.ofNat, inst_positive_square, h, Q.mk_mul, map_mul,
    Q.mk_zero, map_zero, _root_.sub_zero]
  ring

theorem zle_cmp_congr {a a' b b' : ZT k}
    (ha : ZT.toZ Γ a' = ZT.toZ Γ a) (hb : ZT.toZ Γ b' = ZT.toZ Γ b)
    (h : Γ ⊢[PRAAx] zle a b) : Γ ⊢[PRAAx] zle a' b' := by
  refine zle_of_toZ (monus (b.pos + a.neg) (a.pos + b.neg)) ?_
  rw [ha, hb]
  exact zle_toZ h

theorem guarded_square_cmp (b : ZB) (i X z : PTm k)
    (h₀ : Γ ⊢[PRAAx] le one i ⟶ zle (ZT.natLit 0) (b.val i z))
    (h₁ : Γ ⊢[PRAAx] le one (isqrt i) ⟶ zle (ZT.natLit 1) (b.val (square (isqrt i)) z)) :
    Γ ⊢[PRAAx] zle ((ZB.ofNat (positiveSquareBody smoothingWeightBody)).val i (pairT X z))
      ((smoothedDivisorBody b).val i (pairT X z)) := by
  ipra_rcases zero_or_succ i as hi0 | hiPos with [h₀, h₁]
  · have he : ((i ≐ zero) :: Γ) ⊢[PRAAx] sg i ≐ zero := (congrSg hi0).eqTrans sg_zero
    refine zle_of_toZ zero ?_
    rw [toZ_square_mask, toZ_smoothed_at, natEq he, Q.mk_zero, map_zero]
    ring
  · let Δ := (i ≐ succ (pred i)) :: Γ
    let r := isqrt i
    let l := eqb i (square r)
    let v := b.val i z
    let W := inst2 smoothingWeightBody i (pairT X z)
    have hi : Δ ⊢[PRAAx] le one i := Common.one_le_of_pos hiPos
    have h : Δ ⊢[PRAAx] zle (ZT.ofNat l) v := by
      ipra_rcases eq_or_ne i (square r) as he | hne with [hi, h₀, h₁]
      · have hr : _ ⊢[PRAAx] le one r := Isqrt.le_of_sq_le (by ipra_le! with [hi])
        exact zle_cmp_congr (by simp only [l, ZT.toZ_ofNat, ZT.toZ_natLit, Nat.cast_one,
          natEq (eqb_of_eq he), Q.mk_one, map_one])
          (by simp only [v, ZB.toZ_val, natEq (congrInst2 b.pos he (.eqRefl z)),
            natEq (congrInst2 b.neg he (.eqRefl z)), r]) (.impE h₁ hr)
      · exact zle_cmp_congr (by simp only [l, ZT.toZ_ofNat, ZT.toZ_natLit, Nat.cast_zero,
          natEq (eqb_of_ne hne), Q.mk_zero, map_zero]) rfl (.impE h₀ hi)
    let m := monus (v.pos + (ZT.ofNat l).neg) ((ZT.ofNat l).pos + v.neg)
    refine zle_of_toZ (sg i * W * m) ?_
    have e := zle_toZ h
    rw [ZT.toZ_ofNat] at e
    rw [toZ_square_mask, toZ_smoothed_at, Q.mk_mul, Q.mk_mul, map_mul, map_mul]
    change 𝔞 (sg i) * 𝔞 W * 𝔞 l + 𝔞 (sg i) * 𝔞 W * 𝔞 m = 𝔞 (sg i) * 𝔞 W * ZT.toZ Δ v
    linear_combination 𝔞 (sg i) * 𝔞 W * e

#print axioms guarded_square_cmp
#print axioms smoothed_divisor_at

end LeanProofs.IPRA.Foundations.QuadraticSmoothing
