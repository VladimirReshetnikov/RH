import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumPalindrome
import IPRADerivations.Probability.MedianWeighted

/-! For the original sparse-place construction, a weighted mean of
three nonnegative finite vectors on one sphere forces their equality. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedDigitSphere

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit packed_lt weightedDigitBody weighted_digit_body_at)
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def firstScaled (f : PTm 2) : PTm 2 :=
  fstT (var 1)*Syn.subst ![var 0, sndT (sndT (var 1))] f

private def secondScaled (g : PTm 2) : PTm 2 :=
  fstT (sndT (var 1))*Syn.subst ![var 0, sndT (sndT (var 1))] g

private def weightedBody (f g : PTm 2) : PTm 2 :=
  addBody (firstScaled f) (secondScaled g)

private theorem first_scaled_at (f : PTm 2) (i a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (firstScaled f) i (pairT a (pairT b x)) ≐ a*inst2 f i x := by
  let y := pairT a (pairT b x)
  have param : Γ ⊢[PRAAx] sndT (sndT y) ≐ x :=
    (congrSnd (snd_pair a (pairT b x))).eqTrans (snd_pair b x)
  have nested : inst2 (firstScaled f) i y = fstT y*inst2 f i (sndT (sndT y)) := by
    simp [firstScaled,inst2,Syn.subst_subst]
    congr 2
    funext k
    fin_cases k <;> simp
  rw [nested]
  exact congrMul (fst_pair a (pairT b x)) (congrInst2 f (.eqRefl i) param)

private theorem second_scaled_at (g : PTm 2) (i a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (secondScaled g) i (pairT a (pairT b x)) ≐ b*inst2 g i x := by
  let y := pairT a (pairT b x)
  have outer : Γ ⊢[PRAAx] sndT y ≐ pairT b x := snd_pair a (pairT b x)
  have nested : inst2 (secondScaled g) i y = fstT (sndT y)*inst2 g i (sndT (sndT y)) := by
    simp [secondScaled,inst2,Syn.subst_subst]
    congr 2
    funext k
    fin_cases k <;> simp
  rw [nested]
  exact congrMul ((congrFst outer).eqTrans (fst_pair b x))
    (congrInst2 g (.eqRefl i) ((congrSnd outer).eqTrans (snd_pair b x)))

private theorem weighted_body_at (f g : PTm 2) (i a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody f g) i (pairT a (pairT b x)) ≐ a*inst2 f i x+b*inst2 g i x := by
  simp only [weightedBody,inst2_addBody]
  exact congrAdd (first_scaled_at f i a b x) (second_scaled_at g i a b x)

private theorem weighted_sum (f g : PTm 2) (N a b x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (weightedBody f g)) N (pairT a (pairT b x)) ≐
      a*ap2 (sumF f) N x+b*ap2 (sumF g) N x := by
  let y := pairT a (pairT b x)
  have first := sum_scale_bounded (Γ := Γ) (firstScaled f) f N a x y (.allI (.impI (by
    simp only [y,shift_pairT]
    exact first_scaled_at _ _ _ _ _)))
  have second := sum_scale_bounded (Γ := Γ) (secondScaled g) g N b x y (.allI (.impI (by
    simp only [y,shift_pairT]
    exact second_scaled_at _ _ _ _ _)))
  exact (sum_add (firstScaled f) (secondScaled g) N y).eqTrans (congrAdd first second)

private theorem sum_weighted_eq (f g h j : PTm 2) (N x y a b c d : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Syn.shift a*inst2 f (var 0) (Syn.shift x)+Syn.shift b*inst2 g (var 0) (Syn.shift x) ≐
        Syn.shift c*inst2 h (var 0) (Syn.shift y)+Syn.shift d*inst2 j (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] a*ap2 (sumF f) N x+b*ap2 (sumF g) N x ≐
      c*ap2 (sumF h) N y+d*ap2 (sumF j) N y := by
  let l := pairT a (pairT b x)
  let r := pairT c (pairT d y)
  have sum := sum_congr_bounded (weightedBody f g) (weightedBody h j) l r N (.allI (.impI (by
    simp only [l,r,shift_pairT]
    exact (weighted_body_at _ _ _ _ _ _).eqTrans
      ((rows.allOpen.wk.impE Prf.hyp0).eqTrans (weighted_body_at _ _ _ _ _ _).eqSymm))))
  exact (weighted_sum f g N a b x).eqSymm.eqTrans (sum.eqTrans (weighted_sum h j N c d y))

/-- The squared distance identity for one coordinate of the weighted
mean in the original Behrend argument. -/
theorem weighted_mean_square (a b u v w : PTm n)
    (mean : Γ ⊢[PRAAx] (a+b)*v ≐ a*u+b*w) :
    Γ ⊢[PRAAx] a*b*(ad u w*ad u w)+(a+b)*(a+b)*(v*v) ≐ a*(a+b)*(u*u)+b*(a+b)*(w*w) := by
  ipra_lc 𝔞 a * 𝔞 b * natEq (ad_sq u w) +
    (𝔞 ((a+b)*v) + 𝔞 (a*u+b*w)) * natEq mean

/-- Sum of squares of the literal digit vector below its width. -/
def squaredLength (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (sumF (f*f)) N x

private def distanceBody (f h : PTm 2) : PTm 2 := ad f h*ad f h

private theorem distance_body_at (f h : PTm 2) (i x : PTm n) :
    inst2 (distanceBody f h) i x =
      ad (inst2 f i x) (inst2 h i x)*ad (inst2 f i x) (inst2 h i x) := by
  simp only [distanceBody,ad,inst2,PTm.subst_monus,PTm.subst_add,PTm.subst_mul]

/-- Equal squared lengths and a positive weighted mean force the three
digit vectors to agree at every live coordinate. -/
theorem equal_sphere_digits (f g h : PTm 2) (N x a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] squaredLength f N x ≐ squaredLength g N x)
    (right : Γ ⊢[PRAAx] squaredLength g N x ≐ squaredLength h N x)
    (mean : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (Syn.shift a+Syn.shift b)*inst2 g (var 0) (Syn.shift x) ≐
        Syn.shift a*inst2 f (var 0) (Syn.shift x)+Syn.shift b*inst2 h (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift x)) ⋏
        (inst2 g (var 0) (Syn.shift x) ≐ inst2 h (var 0) (Syn.shift x))) := by
  let du := distanceBody f h
  let T := ap2 (sumF du) N x
  let u := squaredLength f N x
  let v := squaredLength g N x
  let w := squaredLength h N x
  have sum : Γ ⊢[PRAAx] a*b*T+(a+b)*(a+b)*v ≐ a*(a+b)*u+b*(a+b)*w := by
    apply sum_weighted_eq du (g*g) (f*f) (h*h)
    ipra_enter [hi] using [PTm.subst_add,PTm.subst_mul]
    rw [distance_body_at]
    simp only [inst2,PTm.subst_mul]
    exact weighted_mean_square _ _ _ _ _ (mean.allOpen.wk.impE hi)
  have luv : Γ ⊢[PRAAx] u ≐ v := left
  have lvw : Γ ⊢[PRAAx] v ≐ w := right
  have cleared : Γ ⊢[PRAAx] a*b*T ≐ zero := by
    ipra_lc natEq sum + 𝔞 (a*(a+b)) * natEq luv - 𝔞 (b*(a+b)) * natEq lvw
  have vanish : Γ ⊢[PRAAx] T ≐ zero :=
    Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul a b ha hb))
      (cleared.eqTrans (mul_zero _).eqSymm)
  ipra_enter [hi] with [ha,hb] using [T,du,subst_ap2,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]
  let z := Syn.shift x
  let i : PTm (n+1) := var 0
  let U := inst2 f i z
  let V := inst2 g i z
  let W := inst2 h i z
  let A := Syn.shift a
  let B := Syn.shift b
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have noDistance : Δ ⊢[PRAAx] ap2 (sumF du) (Syn.shift N) z ≐ zero := by
    simpa only [T,z,Syn.shift,subst_ap2,PTm.subst_zero] using (Order.shift_eq vanish).wk
  have absent : Δ ⊢[PRAAx] ad U W*ad U W ≐ zero := by
    rw [← distance_body_at f h i z]
    exact sum_zero_elim du noDistance hi
  have diff : Δ ⊢[PRAAx] ad U W ≐ zero := Common.eq_of_sq_eq (absent.eqTrans (zero_mul zero).eqSymm)
  have f_le_h : Δ ⊢[PRAAx] le U W :=
    le_congr (.eqRefl _) ((congrAdd (.eqRefl W) diff).eqTrans (add_zero W)) (le_add_ad U W)
  have h_le_f : Δ ⊢[PRAAx] le W U :=
    le_congr (.eqRefl _) ((congrAdd (.eqRefl U) ((add_comm _ _).eqTrans diff)).eqTrans (add_zero U))
      (le_add_ad W U)
  have outer := le_antisymm f_le_h h_le_f
  have mid : Δ ⊢[PRAAx] (A+B)*V ≐ (A+B)*U :=
    (mean.allOpen.wk.impE hi).eqTrans
      ((congrAdd (.eqRefl _) (congrMul (.eqRefl B) outer.eqSymm)).eqTrans (add_mul A B U).eqSymm)
  have equal := Common.mul_cancel_eq (Common.pos_of_one_le (le_trans ha (le_add_right A B))) mid
  exact .andI equal.eqSymm (equal.eqTrans outer)

/-- Each digit of the original width lies below the specified bound. -/
def digitsBelow (f : PTm 2) (N x H : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift H))

private theorem shift_digits {f : PTm 2} {N x H : PTm n} (h : Γ ⊢[PRAAx] digitsBelow f N x H) :
    Γ.map Fm.shift ⊢[PRAAx] digitsBelow f (Syn.shift N) (Syn.shift x) (Syn.shift H) := by
  have lift (t : PTm n) :
      Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift t) = Syn.shift (Syn.shift t) :=
    subst_up_shift_pal (fun i : Fin n => var i.succ) t
  simpa only [digitsBelow,Fm.shift,Fm.subst_all,Fm.subst_imp,subst_lt,subst_inst2,Syn.subst_var,Syn.up_zero,lift]
    using h.shift

private theorem packed_weighted (f g : PTm 2) (N x B a b : PTm n) :
    Γ ⊢[PRAAx] packed (weightedBody f g) N (pairT a (pairT b x)) B ≐
      a*packed f N x B+b*packed g N x B := by
  let d := weightedBody f g
  let p := pairT a (pairT b x)
  let left := weightedDigitBody d
  let rightF := weightedDigitBody f
  let rightG := weightedDigitBody g
  have sum : Γ ⊢[PRAAx] one*ap2 (sumF left) N (pairT B p)+zero*ap2 (sumF left) N (pairT B p) ≐
      a*ap2 (sumF rightF) N (pairT B x)+b*ap2 (sumF rightG) N (pairT B x) := by
    apply sum_weighted_eq
    ipra_enter [row] using [p,shift_pairT,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let C := Syn.shift B
    let A := Syn.shift a
    let D := Syn.shift b
    let w := pairT A (pairT D z)
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] inst2 left i (pairT C w) ≐
        (A*inst2 f i z+D*inst2 g i z)*pw C i :=
      (weighted_digit_body_at d i w C).eqTrans (congrMul (weighted_body_at f g i A D z) (.eqRefl _))
    have u : Δ ⊢[PRAAx] inst2 rightF i (pairT C z) ≐ inst2 f i z*pw C i := weighted_digit_body_at f i z C
    have v : Δ ⊢[PRAAx] inst2 rightG i (pairT C z) ≐ inst2 g i z*pw C i := weighted_digit_body_at g i z C
    exact ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)).eqTrans
      (e.eqTrans ((by ipra_ring : Δ ⊢[PRAAx] (A*inst2 f i z+D*inst2 g i z)*pw C i ≐
        A*(inst2 f i z*pw C i)+D*(inst2 g i z*pw C i)).eqTrans
        (congrAdd (congrMul (.eqRefl A) u.eqSymm) (congrMul (.eqRefl D) v.eqSymm))))
  have head : Γ ⊢[PRAAx] packed d N p B ≐
      one*ap2 (sumF left) N (pairT B p)+zero*ap2 (sumF left) N (pairT B p) := by
    change Γ ⊢[PRAAx] ap2 (sumF left) N (pairT B p) ≐ _
    ipra_ring
  exact head.eqTrans sum

private theorem weighted_digits_below (f g : PTm 2) (N x H L a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (weights : Γ ⊢[PRAAx] le (a+b) L)
    (u : Γ ⊢[PRAAx] digitsBelow f N x H) (w : Γ ⊢[PRAAx] digitsBelow g N x H) :
    Γ ⊢[PRAAx] digitsBelow (weightedBody f g) N (pairT a (pairT b x)) (L*H) := by
  unfold digitsBelow at *
  ipra_enter [hi] with [ha,weights] using [shift_pairT,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,PTm.subst_mul]
  let i : PTm (n+1) := var 0
  let z := Syn.shift x
  let A := Syn.shift a
  let B := Syn.shift b
  let C := Syn.shift H
  let D := Syn.shift L
  let U := inst2 f i z
  let W := inst2 g i z
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have ub := Order.mul_lt_mul_left ha (u.allOpen.wk.impE hi)
  have wb := mul_le_mul_left B (le_of_lt (w.allOpen.wk.impE hi))
  have combined : Δ ⊢[PRAAx] lt (A*U+B*W) (A*C+B*C) :=
    le_congr (by ipra_ring : Δ ⊢[PRAAx] succ (A*U)+B*W ≐ succ (A*U+B*W))
      (.eqRefl _) (add_le_add₂ ub wb)
  have larger : Δ ⊢[PRAAx] le (A*C+B*C) (D*C) :=
    le_congr (add_mul A B C) (.eqRefl _) (mul_le_mul_right C weights)
  exact lt_congr (weighted_body_at f g i A B z).eqSymm (.eqRefl _) (lt_of_lt_of_le combined larger)

private theorem equal_packed_digits (f g : PTm 2) (N x y B : PTm n)
    (u : Γ ⊢[PRAAx] digitsBelow f N x B) (w : Γ ⊢[PRAAx] digitsBelow g N y B)
    (same : Γ ⊢[PRAAx] packed f N x B ≐ packed g N y B) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)) := by
  refine .allI (.impI ?_)
  have he := Order.shift_eq same
  have step : Γ.map Fm.shift ⊢[PRAAx] packed f (Syn.shift N) (Syn.shift x) (Syn.shift B) ≐
      packed g (Syn.shift N) (Syn.shift y) (Syn.shift B) := by
    simpa only [Syn.shift,LeanProofs.IPRA.Foundations.ConstantRadixPacking.subst_packed] using he
  have a := packed_digit f (Syn.shift N) (Syn.shift x) (Syn.shift B) (var 0) (shift_digits u).wk Prf.hyp0
  have b := packed_digit g (Syn.shift N) (Syn.shift y) (Syn.shift B) (var 0) (shift_digits w).wk Prf.hyp0
  exact a.eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF step.wk (.eqRefl _)) (.eqRefl _)).eqTrans b)

private theorem packed_eq_of_digits (f g : PTm 2) (N x B : PTm n)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] packed f N x B ≐ packed g N x B := by
  apply sum_congr_bounded
  refine .allI (.impI ?_)
  rw [shift_pairT]
  exact (weighted_digit_body_at f _ _ _).eqTrans
    ((congrMul (same.allOpen.wk.impE Prf.hyp0) (.eqRefl _)).eqTrans (weighted_digit_body_at g _ _ _).eqSymm)

/-- The original weighted congruence reduces to a coordinatewise mean
in radix `L*H` when both packed sides lie below the stated order. -/
theorem packed_congruence_digit_mean (f g h : PTm 2) (N x H L order a b : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le one a) (weights : Γ ⊢[PRAAx] le (a+b) L)
    (orderBound : Γ ⊢[PRAAx] le (pw (L*H) N) order)
    (u : Γ ⊢[PRAAx] digitsBelow f N x H) (v : Γ ⊢[PRAAx] digitsBelow g N x H)
    (w : Γ ⊢[PRAAx] digitsBelow h N x H)
    (same : Γ ⊢[PRAAx] rem ((a+b)*packed g N x (L*H)) order ≐
      rem (a*packed f N x (L*H)+b*packed h N x (L*H)) order) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (Syn.shift a+Syn.shift b)*inst2 g (var 0) (Syn.shift x) ≐
        Syn.shift a*inst2 f (var 0) (Syn.shift x)+Syn.shift b*inst2 h (var 0) (Syn.shift x)) := by
  let B := L*H
  let l := weightedBody g g
  let r := weightedBody f h
  let x₁ := pairT (a+b) (pairT zero x)
  let x₂ := pairT a (pairT b x)
  let P := packed l N x₁ B
  let Q := packed r N x₂ B
  have ha' : Γ ⊢[PRAAx] le one (a+b) := le_trans ha (le_add_right a b)
  have hL := le_trans ha' weights
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul L H hL hH
  have ho := Common.pos_of_one_le (le_trans (pw_one_le hB N) orderBound)
  have ld : Γ ⊢[PRAAx] digitsBelow l N x₁ B := weighted_digits_below g g N x H L (a+b) zero ha'
    (le_congr (add_zero _).eqSymm (.eqRefl L) weights) v v
  have rd : Γ ⊢[PRAAx] digitsBelow r N x₂ B := weighted_digits_below f h N x H L a b ha weights u w
  have pl : Γ ⊢[PRAAx] lt P order := lt_of_lt_of_le (packed_lt l N x₁ B ld) orderBound
  have qr : Γ ⊢[PRAAx] lt Q order := lt_of_lt_of_le (packed_lt r N x₂ B rd) orderBound
  have prep : Γ ⊢[PRAAx] P ≐ (a+b)*packed g N x B :=
    (packed_weighted g g N x B (a+b) zero).eqTrans
      ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _))
  have congruent : Γ ⊢[PRAAx] rem P order ≐ rem Q order :=
    (congrAp2 remF prep (.eqRefl order)).eqTrans
      (same.eqTrans (congrAp2 remF (packed_weighted f h N x B a b).eqSymm (.eqRefl order)))
  have eq : Γ ⊢[PRAAx] P ≐ Q :=
    (Division.div_mod_of_lt ho pl).andE₂.eqSymm.eqTrans (congruent.eqTrans (Division.div_mod_of_lt ho qr).andE₂)
  have rows := equal_packed_digits l r N x₁ x₂ B ld rd eq
  ipra_enter [hi] using [PTm.subst_add]
  let j : PTm (n+1) := var 0
  let z := Syn.shift x
  let A := Syn.shift a
  let C := Syn.shift b
  let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
  have entry : Δ ⊢[PRAAx] inst2 l j (pairT (A+C) (pairT zero z)) ≐ inst2 r j (pairT A (pairT C z)) := by
    simpa only [x₁,x₂,j,z,A,C,Δ,Syn.shift,subst_pairT,PTm.subst_add,PTm.subst_zero] using (rows.allOpen.wk.impE hi)
  have lread : Δ ⊢[PRAAx] inst2 l j (pairT (A+C) (pairT zero z)) ≐ (A+C)*inst2 g j z :=
    (weighted_body_at g g j (A+C) zero z).eqTrans
      ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _))
  exact lread.eqSymm.eqTrans (entry.eqTrans (weighted_body_at f h j A C z))

/-- Exact digit-sphere consequence for the original radix codes,
including the congruence modulo the place-class order. -/
theorem equal_sphere_codes (f g h : PTm 2) (N x H L order a b : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (weights : Γ ⊢[PRAAx] le (a+b) L)
    (orderBound : Γ ⊢[PRAAx] le (pw (L*H) N) order)
    (u : Γ ⊢[PRAAx] digitsBelow f N x H) (v : Γ ⊢[PRAAx] digitsBelow g N x H)
    (w : Γ ⊢[PRAAx] digitsBelow h N x H)
    (left : Γ ⊢[PRAAx] squaredLength f N x ≐ squaredLength g N x)
    (right : Γ ⊢[PRAAx] squaredLength g N x ≐ squaredLength h N x)
    (same : Γ ⊢[PRAAx] rem ((a+b)*packed g N x (L*H)) order ≐
      rem (a*packed f N x (L*H)+b*packed h N x (L*H)) order) :
    Γ ⊢[PRAAx] packed f N x (L*H) ≐ packed g N x (L*H) ⋏
      packed g N x (L*H) ≐ packed h N x (L*H) := by
  have mean := packed_congruence_digit_mean f g h N x H L order a b hH ha weights orderBound u v w same
  have eq := equal_sphere_digits f g h N x a b ha hb left right mean
  exact .andI (packed_eq_of_digits f g N x (L*H) (.allI (.impI (eq.allOpen.wk.impE Prf.hyp0).andE₁)))
    (packed_eq_of_digits g h N x (L*H) (.allI (.impI (eq.allOpen.wk.impE Prf.hyp0).andE₂)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedDigitSphere
