import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharDivisorBounds
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Square contributions to the smoothed real character divisor sum

A bounded change of index collects the positive-square terms of an arbitrary natural weight.
The real character divisor-count bounds then give the smoothed square mass as a lower bound
for the actual signed convolution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (one_inst)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (shift_inst2)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n

private theorem isqrt_square (n : PTm k) : Γ ⊢[PRAAx] isqrt (square n) ≐ n :=
  isqrt_unique (le_refl _)
    (lt_congr (.eqRefl _) (congrMul (succ_eq_add_one _) (succ_eq_add_one _))
      (Common.sq_lt_sq (le_refl (succ n))))

private theorem square_index_eqb {d j r : PTm k} (hd : Γ ⊢[PRAAx] d ≐ square (succ r)) :
    Γ ⊢[PRAAx] eqb d (square (succ j)) ≐ eqb r j := by
  refine (Common.congrEqb hd (.eqRefl _)).eqTrans ?_
  refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI ?_)
  · exact .impE Prf.hyp1 (congrMul (congrSucc Prf.hyp0) (congrSucc Prf.hyp0))
  · exact succ_inj (Common.eq_of_sq_eq Prf.hyp0)

/-- Retain only the positive square arguments of the natural body `w`. -/
def positiveSquareBody (w : PTm 2) : PTm 2 :=
  (sg (var 0) * eqb (var 0) (square (isqrt (var 0)))) * w

private def squareGrid (w : PTm 2) : PTm 3 :=
  eqb (var 0) (square (succ (var 1))) * Syn.subst ![var 0, var 2] w

/-- Read `w` at the square of the successor of its index. -/
def squareValues (w : PTm 2) : PTm 2 :=
  Syn.subst ![square (succ (var 0)), var 1] w

private theorem inst_square_grid (w : PTm 2) (d j x : PTm k) :
    inst3 (squareGrid w) d j x = eqb d (square (succ j)) * inst2 w d x := by
  simp only [inst3, squareGrid, square, PTm.subst_mul, subst_eqb,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, subst_reindex2]

theorem inst_square_values (w : PTm 2) (j x : PTm k) :
    inst2 (squareValues w) j x = inst2 w (square (succ j)) x := by
  simp only [inst2, squareValues, square, subst_reindex2, ConciseIPRA.PTm.subst_succ,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem inst_positive_square (w : PTm 2) (d x : PTm k) :
    inst2 (positiveSquareBody w) d x = (sg d * eqb d (square (isqrt d))) * inst2 w d x := by
  simp [inst2, positiveSquareBody, square, isqrt]

private theorem square_grid_row_at (w : PTm 2) (d j x : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (squareGrid w)) j (pairT d x) ≐
      eqb d (square (succ j)) * inst2 w d x := by
  rw [inst2_rowB, inst_square_grid]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _))
    (congrInst2 w (fst_pair _ _) (snd_pair _ _))

private theorem square_grid_col (w : PTm 2) {n j : PTm k} (x : PTm k) (h : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] inst2 (pB (squareGrid w)) j (pairT (succ (square n)) x) ≐
      inst2 (squareValues w) j x := by
  rw [inst_square_values]
  have h' := Order.lt_succ_of_le (sq_le_sq h)
  refine (pB_at _ _ _ _).eqTrans ((sum_congr_bounded (colB (squareGrid w)) (dB w) _
    (pairT (square (succ j)) x) _ (.allI (.impI ?_))).eqTrans (sum_delta w h'))
  simp only [inst2_colB, inst_square_grid, inst2_dB, shift_pairT, square, SumPhi.shift_mul',
    shift_succ'']
  exact congrMul ((Common.congrEqb (.eqRefl _) (congrMul (congrSucc (fst_pair _ _))
    (congrSucc (fst_pair _ _)))).eqTrans ((eqb_comm' _ _).eqTrans
    (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _))))
    (congrInst2 w (.eqRefl _) ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm))

private theorem square_grid_row_zero (w : PTm 2) (d n x : PTm k)
    (h : Γ.map Fm.shift ⊢[PRAAx] neg (Syn.shift d ≐ square (succ (var 0)))) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (squareGrid w))) n (pairT d x) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  exact (square_grid_row_at w _ _ _).eqTrans (mul_eq_zero_of_left (eqb_of_ne h.wk))

private theorem square_grid_row_single (w : PTm 2) {d n r : PTm k} (x : PTm k)
    (hd : Γ ⊢[PRAAx] d ≐ square (succ r)) (hr : Γ ⊢[PRAAx] lt r n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (squareGrid w))) n (pairT d x) ≐ inst2 w d x := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ square (succ (Syn.shift r)) := by
    simpa only [square, SumPhi.shift_mul', shift_succ''] using Order.shift_eq hd
  have hs := sum_scale_bounded (rowB (squareGrid w)) (dB (one : PTm 2)) n
    (inst2 w d x) (pairT r zero) (pairT d x) (.allI (.impI (by
      simp only [shift_pairT, shift_inst2, inst2_dB, one_inst]
      refine (square_grid_row_at w _ _ _).eqTrans ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) ?_))
      exact (square_index_eqb hd'.wk).eqTrans ((Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _)).eqTrans
        (Common.mul_one_right' _)))))
  have hdelta := sum_delta (one : PTm 2) (x := zero) hr
  rw [one_inst] at hdelta
  exact hs.eqTrans ((congrMul (.eqRefl _) hdelta).eqTrans (Common.mul_one_right _))

private theorem square_grid_row (w : PTm 2) {d n : PTm k} (x : PTm k)
    (h : Γ ⊢[PRAAx] le d (square n)) :
    Γ ⊢[PRAAx] inst2 (positiveSquareBody w) d x ≐
      inst2 (oB (squareGrid w)) d (pairT n x) := by
  rw [inst_positive_square]
  refine .eqTrans ?_ (oB_at _ _ _ _).eqSymm
  ipra_rcases zero_or_succ d as hd | hdPos with [h]
  · have hd' : ((d ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx] Syn.shift d ≐ zero := by
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using Order.shift_eq hd
    have lhs0 : ((d ≐ zero) :: Γ) ⊢[PRAAx]
        (sg d * eqb d (square (isqrt d))) * inst2 w d x ≐ zero := by
      ipra_rw [congrSg hd, sg_zero, zero_mul, zero_mul]
    refine lhs0.eqTrans (square_grid_row_zero w d n x (.impI ?_)).eqSymm
    exact succ_ne_zero (Common.eq_of_sq_eq
      ((Prf.hyp0.eqSymm.eqTrans hd'.wk).eqTrans (zero_mul zero).eqSymm))
  · have hs := (congrSg hdPos).eqTrans (sg_succ _)
    ipra_rcases eq_or_ne d (square (isqrt d)) as hdSq | hn with [h, hdPos, hs]
    · let Δ := (d ≐ square (isqrt d)) :: (d ≐ succ (pred d)) :: Γ
      have hr : Δ ⊢[PRAAx] isqrt d ≐ succ (pred (isqrt d)) :=
        Common.pos_of_one_le (Isqrt.le_of_sq_le (by ipra_le! with [hdPos]))
      have hrN' : Δ ⊢[PRAAx] lt (pred (isqrt d)) n := by
        have hrN := Common.le_of_sq_le (le_congr hdSq (.eqRefl _) h)
        ipra_le! with [hr, hrN]
      have rhs := square_grid_row_single w x (hdSq.eqTrans (congrMul hr hr)) hrN'
      ipra_rw [hs, eqb_of_eq hdSq, one_mul, one_mul, rhs]
    · let Δ := neg (d ≐ square (isqrt d)) :: (d ≐ succ (pred d)) :: Γ
      have hn' : Δ.map Fm.shift ⊢[PRAAx] neg (Syn.shift d ≐ square (isqrt (Syn.shift d))) := by
        simpa [Δ, Fm.shift, Syn.shift, square, isqrt] using hn.shift
      have lhs0 : Δ ⊢[PRAAx] (sg d * eqb d (square (isqrt d))) * inst2 w d x ≐ zero := by
        ipra_rw [eqb_of_ne hn, mul_zero, zero_mul]
      refine lhs0.eqTrans (square_grid_row_zero w d n x (.impI ?_)).eqSymm
      have he : ((Syn.shift d ≐ square (succ (var 0))) :: Δ.map Fm.shift) ⊢[PRAAx]
          isqrt (Syn.shift d) ≐ succ (var 0) :=
        (congrAp1 isqrtF Prf.hyp0).eqTrans (isqrt_square _)
      exact .impE hn'.wk (Prf.hyp0.eqTrans (congrMul he.eqSymm he.eqSymm))

/-- Reindex a weighted sum over positive squares at most `N²` by the roots `1,…,N`. -/
theorem positive_square_sum (w : PTm 2) (N x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (positiveSquareBody w)) (succ (square N)) x ≐
      ap2 (sumF (squareValues w)) N x := by
  let a := squareGrid w
  let M := succ (square N)
  have hshift : Syn.shift M = succ (square (Syn.shift N)) := by simp [M, square, Syn.shift]
  refine (sum_congr_bounded (positiveSquareBody w) (oB a) x (pairT N x) M
    (.allI (.impI ?_))).eqTrans ((fubini a M N x).eqTrans
      (sum_congr_bounded (pB a) (squareValues w) (pairT M x) x N (.allI (.impI ?_))))
  · simp only [shift_pairT, hshift]
    exact square_grid_row w _ (Order.le_of_lt_succ Prf.hyp0)
  · simp only [shift_pairT, hshift]
    exact square_grid_col w _ Prf.hyp0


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

private theorem zle_cmp_congr {a a' b b' : ZT k}
    (ha : ZT.toZ Γ a' = ZT.toZ Γ a) (hb : ZT.toZ Γ b' = ZT.toZ Γ b)
    (h : Γ ⊢[PRAAx] zle a b) : Γ ⊢[PRAAx] zle a' b' := by
  refine zle_of_toZ (monus (b.pos + a.neg) (a.pos + b.neg)) ?_
  rw [ha, hb]
  exact zle_toZ h

private theorem guarded_square_cmp (b : ZB) (i X z : PTm k)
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

private theorem shift_smoothed_positive_law {χp χm : PTm 2} {q t : PTm k}
    (h : Γ ⊢[PRAAx] realCharMulP χp χm q t) :
    Γ.map Fm.shift ⊢[PRAAx] realCharMulP χp χm (Syn.shift q) (Syn.shift t) := by
  have h' := h.shift
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, rem, subst_ap2,
    PTm.subst_mul, PTm.subst_add, subst_up_shift', Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var] at h'
  exact h'

private theorem shift_smoothed_negative_law {χp χm : PTm 2} {q t : PTm k}
    (h : Γ ⊢[PRAAx] realCharMulM χp χm q t) :
    Γ.map Fm.shift ⊢[PRAAx] realCharMulM χp χm (Syn.shift q) (Syn.shift t) := by
  have h' := h.shift
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, rem, subst_ap2,
    PTm.subst_mul, PTm.subst_add, subst_up_shift', Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var] at h'
  exact h'

/-- The square contributions bound the actual signed smoothed divisor sum from below. -/
theorem real_char_smoothed_square_mass (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (N : PTm k) :
    let z := pairT (square N) (pairT q t)
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (ap2 (sumF (squareValues smoothingWeightBody)) N z))
      ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ (square N)) z) := by
  let X := square N
  let z := pairT X (pairT q t)
  let b := realCharDivisorBody χp χm
  let f := ZB.ofNat (positiveSquareBody smoothingWeightBody)
  have he : ZT.toZ Γ (ZT.ofNat (ap2 (sumF (squareValues smoothingWeightBody)) N z)) =
      ZT.toZ Γ (f.sum (succ X) z) := by
    rw [ZT.toZ_ofNat, ZB.toZ_sum_ofNat, natEq (positive_square_sum (Γ := Γ) smoothingWeightBody N z)]
  refine zle_cmp_congr he rfl (ZB.sum_zle f (smoothedDivisorBody b) z (succ X) (.allI (.impI ?_)))
  simp only [z, shift_pairT]
  have hQ := Order.shift_one_le hq
  have hp' := shift_smoothed_positive_law hp
  have hm' := shift_smoothed_negative_law hm
  have hb' : Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      le (inst2 χp (var 0) (Syn.shift (Syn.shift t)) + inst2 χm (var 0) (Syn.shift (Syn.shift t))) one) := by
    have h' := hb.shift
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_inst2, PTm.subst_add,
      subst_up_shift', Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] at h'
    exact h'
  have hoP : Γ.map Fm.shift ⊢[PRAAx] inst2 χp (rem one (Syn.shift q)) (Syn.shift t) ≐ one := by
    simpa [Syn.shift] using Order.shift_eq h1P
  have hoM : Γ.map Fm.shift ⊢[PRAAx] inst2 χm (rem one (Syn.shift q)) (Syn.shift t) ≐ zero := by
    simpa [Syn.shift] using Order.shift_eq h1M
  refine guarded_square_cmp b (var 0) _ _ (.impI ?_) (.impI ?_)
  · exact (real_char_divisor_bounds χp χm hQ.wk.wk hp'.wk.wk hm'.wk.wk hb'.wk.wk hoP.wk.wk hoM.wk.wk
      Prf.hyp0).andE₁
  · exact (real_char_divisor_bounds χp χm hQ.wk.wk hp'.wk.wk hm'.wk.wk hb'.wk.wk hoP.wk.wk hoM.wk.wk
      Prf.hyp0).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
