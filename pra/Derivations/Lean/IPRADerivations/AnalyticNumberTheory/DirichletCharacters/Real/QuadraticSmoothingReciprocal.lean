import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingAbel
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingMass
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingMargin

/-!
# The finite real character margin at one

The exact factorial-cleared reciprocal row is the sum of the grouped smoothing
kernel and its signed error with the same character coefficients. The square
mass lower bound and the Abel error budget then give the finite margin.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private def reciprocalWeight : PTm 2 := quo (fact (fstT (var 1))) (succ (var 0))

/-- The `i+1` character term times `Y!/(i+1)`, with parameter `⟨Y,⟨q,t⟩⟩`. -/
def reciprocalCharacterBody (χ : PTm 2) : PTm 2 :=
  AbelParts.agB (LeanProofs.IPRA.sndB (shiftBody (perB χ))) reciprocalWeight

theorem reciprocal_character_at (χ : PTm 2) (i Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 (reciprocalCharacterBody χ) i (pairT Y z) ≐
      inst2 (perB χ) (succ i) z * quo (fact Y) (succ i) := by
  rw [reciprocalCharacterBody, AbelParts.inst2_agB, LeanProofs.IPRA.inst2_sndB, inst2_shiftBody]
  refine congrMul (congrInst2 (perB χ) (.eqRefl _) (snd_pair _ _)) ?_
  simp only [reciprocalWeight, inst2, quo, fact, subst_ap2, subst_fstT, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 quoF (congrAp2 _ (fst_pair _ _) (.eqRefl _)) (.eqRefl _)

/-- The literal signed factorial reciprocal row. -/
def reciprocalCharacter (χp χm : PTm 2) : ZB := ⟨reciprocalCharacterBody χp, reciprocalCharacterBody χm⟩

private def kernelWeight : PTm 2 :=
  quadraticSmoothingKernel (succ (var 0)) (fstT (var 1)) (sndT (sndT (var 1)))

private theorem kernel_weight_at (i X Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 kernelWeight i (smoothingParam X Y z) ≐ quadraticSmoothingKernel (succ i) X z := by
  simp only [kernelWeight, quadraticSmoothingKernel, inst2, quo, subst_ap2, subst_pairT, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx := fst_pair (Γ := Γ) X (pairT Y z)
  exact congrAp2 (sumF (multipleWeight smoothingWeightBody)) (congrAp2 quoF hx (.eqRefl _))
    (congrPairT (.eqRefl _) (congrPairT hx (snd_pair (Γ := Γ) X (pairT Y z)).sndE))

private def characterWeighted (χp χm w : PTm 2) : ZB :=
  ⟨AbelParts.agB (smoothingCharacterIndex χp) w, AbelParts.agB (smoothingCharacterIndex χm) w⟩

/-- The literal signed smoothing-error row, with the same character coefficients. -/
def reciprocalSmoothingError (χp χm : PTm 2) : ZB := characterWeighted χp χm smoothingErrorWeight

private theorem character_weight_at (χ w : PTm 2) (i X Y z K : PTm k)
    (hK : Γ ⊢[PRAAx] inst2 w i (smoothingParam X Y z) ≐ K) :
    Γ ⊢[PRAAx] inst2 (AbelParts.agB (smoothingCharacterIndex χ) w) i (smoothingParam X Y z) ≐
      inst2 (perB χ) (succ i) z * K := by
  rw [AbelParts.inst2_agB]
  exact congrMul (smoothing_character_index_at χ _ _ _ _) hK

private theorem kernel_zero_after {b X : PTm k} (z : PTm k) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt X b) : Γ ⊢[PRAAx] quadraticSmoothingKernel b X z ≐ zero :=
  (congrAp2 (sumF (multipleWeight smoothingWeightBody)) (Division.div_mod_of_lt hb h).andE₁ (.eqRefl _)).eqTrans
    (sum_zero _ _)

private theorem kernel_sum_cut (χ : PTm 2) {X Y : PTm k} (z : PTm k) (hXY : Γ ⊢[PRAAx] le X Y) :
    let f := AbelParts.agB (smoothingCharacterIndex χ) kernelWeight
    let w := smoothingParam X Y z
    Γ ⊢[PRAAx] ap2 (sumF f) Y w ≐ ap2 (sumF f) X w := by
  intro f w
  refine (congrAp2 (sumF f) (eq_add_of_le hXY) (.eqRefl w)).eqTrans
    (sum_cut_add f X (monus Y X) w (.allI ?_))
  simp only [f, w, smoothingParam, shift_pairT, AbelParts.inst2_agB]
  exact mul_eq_zero_of_right ((kernel_weight_at _ _ _ _).eqTrans
    (kernel_zero_after _ (Common.succ_pos _) (Order.lt_succ_of_le (le_add_right (Syn.shift X) (var 0)))))

private theorem signed_shift_sum (b : ZB) (X y : PTm k) :
    ZT.toZ Γ (b.sum (succ X) y) =
      ZT.toZ Γ (b.val zero y) + ZT.toZ Γ ((⟨shiftBody b.pos, shiftBody b.neg⟩ : ZB).sum X y) := by
  ipra_lc [ZB.toZ_sum, ZB.toZ_val] natEq (sum_shift b.pos X y) - natEq (sum_shift b.neg X y)

private theorem kernel_character_sum (χp χm : PTm 2) (X Y q t : PTm k) :
    let y := pairT q t
    let v := pairT X (pairT X y)
    Γ ⊢[PRAAx] ZT.eq ((smoothedCharacterBody χp χm).sum (succ X) v)
      ((characterWeighted χp χm kernelWeight).sum X (smoothingParam X Y y)) := by
  intro y v
  let b := smoothedCharacterBody χp χm; let b' : ZB := ⟨shiftBody b.pos, shiftBody b.neg⟩
  let f := characterWeighted χp χm kernelWeight
  apply ZT.derive
  rw [signed_shift_sum b X v,
    show ZT.toZ Γ (b.val zero v) = 0 by
      rw [ZT.toZ_eq (smoothed_character_at χp χm zero X q t), ZT.toZ_mul, ZT.toZ_ofNat,
        natEq (mul_eq_zero_of_left sg_zero), Q.mk_zero, map_zero]; ring,
    _root_.zero_add, ZB.toZ_sum_congr b' f v (smoothingParam X Y y) X (.allI (.impI (by
      simp only [v, y, smoothingParam, shift_pairT]
      let C := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
      have read (χ : PTm 2) := natEq (character_weight_at (Γ := C) χ kernelWeight (var 0)
        (Syn.shift X) (Syn.shift Y) (pairT (Syn.shift q) (Syn.shift t)) _ (kernel_weight_at _ _ _ _))
      apply ZT.derive
      simp only [b', f, characterWeighted, ZB.toZ_val, inst2_shiftBody]
      rw [← ZB.toZ_val, ZT.toZ_eq (smoothed_character_at (Γ := C) χp χm (succ (var 0))
        (Syn.shift X) (Syn.shift q) (Syn.shift t))]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (sg_succ (Γ := C) (var 0)),
        Q.mk_mul, map_mul, Q.mk_one, map_one, _root_.one_mul, ZB.toZ_val, realPeriodicBody]
      rw [read χp, read χm, Q.mk_mul, Q.mk_mul, map_mul, map_mul]; ring)))]

private theorem smoothed_divisor_as_kernel (χp χm : PTm 2) {X Y : PTm k} (q t : PTm k)
    (hXY : Γ ⊢[PRAAx] le X Y) :
    let y := pairT q t
    Γ ⊢[PRAAx] ZT.eq ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) (pairT X y))
      ((characterWeighted χp χm kernelWeight).sum Y (smoothingParam X Y y)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (smoothed_divisor_reindex (Γ := Γ) χp χm X q t),
    ZT.toZ_eq (kernel_character_sum (Γ := Γ) χp χm X Y q t), ZB.toZ_sum, ZB.toZ_sum]
  simp only [characterWeighted, natEq (kernel_sum_cut (Γ := Γ) _ (pairT q t) hXY)]

private def scaledBody (f : PTm 2) : PTm 2 := fstT (var 1) * LeanProofs.IPRA.sndB f

private theorem scaled_body_at (f : PTm 2) (i K z : PTm k) :
    Γ ⊢[PRAAx] inst2 (scaledBody f) i (pairT K z) ≐ K * inst2 f i z := by
  simp only [scaledBody, inst2, PTm.subst_mul, subst_fstT, Syn.subst_var, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] fstT (pairT K z) * inst2 (LeanProofs.IPRA.sndB f) i (pairT K z) ≐ _
  rw [LeanProofs.IPRA.inst2_sndB]
  exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl _) (snd_pair _ _))

private theorem scaled_sum (f : PTm 2) (N K z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledBody f)) N (pairT K z) ≐ K * ap2 (sumF f) N z := by
  refine sum_scale_bounded _ _ N K z (pairT K z) (.allI (.impI ?_))
  simp only [shift_pairT]; exact scaled_body_at f _ _ _

private theorem reciprocal_row_split (χ : PTm 2) (X Y z : PTm k) :
    let w := smoothingParam X Y z
    let a := smoothingCharacterIndex χ
    Γ ⊢[PRAAx] (two * cube X) * ap2 (sumF (reciprocalCharacterBody χ)) Y (pairT Y z) ≐
      (num 6 * fact Y) * ap2 (sumF (AbelParts.agB a kernelWeight)) Y w +
        ap2 (sumF (AbelParts.agB a smoothingErrorWeight)) Y w := by
  intro w a
  let kr := AbelParts.agB a kernelWeight; let er := AbelParts.agB a smoothingErrorWeight
  let tr := reciprocalCharacterBody χ; let D := two * cube X; let F := num 6 * fact Y
  exact (scaled_sum tr Y D (pairT Y z)).eqSymm.eqTrans
    ((sum_add2 (scaledBody kr) er (scaledBody tr) (K := Y) (x := pairT F w) (x' := w) (z := pairT D (pairT Y z))
      (.allI (.impI (by
        simp only [w, smoothingParam, shift_pairT, D, F, cube, square, SumPhi.shift_mul']
        let s : PTm k → PTm (k + 1) := Syn.shift; let i : PTm (k + 1) := var 0
        let C := lt i (s Y) :: Γ.map Fm.shift; let D' := two * cube (s X); let F' := num 6 * fact (s Y)
        have ht := natEq ((scaled_body_at (Γ := C) tr i D' (pairT (s Y) (s z))).eqTrans
          (congrMul (.eqRefl _) (reciprocal_character_at χ i (s Y) (s z))))
        have hk := natEq ((scaled_body_at (Γ := C) kr i F' (smoothingParam (s X) (s Y) (s z))).eqTrans
          (congrMul (.eqRefl _) (character_weight_at χ kernelWeight i (s X) (s Y) (s z) _ (kernel_weight_at _ _ _ _))))
        have hr := natEq (character_weight_at (Γ := C) χ smoothingErrorWeight i (s X) (s Y) (s z) _
          ((smoothing_error_weight_at i (s X) (s Y) (s z)).eqTrans
            ((congrMul (Totatives.sg_lt Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _))))
        have hsZ := natEq ((quadratic_smoothing_error_bounds (Γ := C) (X := s X) (Common.succ_pos i) Prf.hyp0 (s z)).andE₁)
        rw [show Syn.shift (fact Y) = fact (s Y) by simp [Syn.shift, s, fact],
          show Syn.shift (two : PTm k) = two by simp [Syn.shift, two],
          show Syn.shift (num 6 : PTm k) = num 6 by simp [Syn.shift]]
        change C ⊢[PRAAx] inst2 (scaledBody tr) i (pairT D' (pairT (s Y) (s z))) ≐
          inst2 (scaledBody kr) i (pairT F' (smoothingParam (s X) (s Y) (s z))) +
            inst2 er i (smoothingParam (s X) (s Y) (s z))
        apply deriveNat; rw [ht, Q.mk_add, map_add, hk, hr]; dsimp only [D', F']; ipra_simps
        linear_combination 𝔞 (inst2 (perB χ) (succ i) (s z)) * hsZ)))).eqTrans
      (congrAdd (scaled_sum kr Y F w) (.eqRefl _)))

/-- The exact signed reciprocal split for the actual smoothed divisor and error rows. -/
theorem real_char_reciprocal_split (χp χm : PTm 2) {X Y : PTm k} (q t : PTm k)
    (hXY : Γ ⊢[PRAAx] le X Y) :
    let z := pairT q t
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y z)
    let S := (smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) (pairT X z)
    let E := (reciprocalSmoothingError χp χm).sum Y (smoothingParam X Y z)
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (two * cube X) * T) (ZT.ofNat (num 6 * fact Y) * S + E) := by
  have hP := natEq (reciprocal_row_split (Γ := Γ) χp X Y (pairT q t))
  have hM := natEq (reciprocal_row_split (Γ := Γ) χm X Y (pairT q t))
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_eq (smoothed_divisor_as_kernel χp χm q t hXY)]
  simp only [ZT.toZ_ofNat, ZB.toZ_sum, reciprocalCharacter, reciprocalSmoothingError, characterWeighted]
  simp only [Q.mk_mul, Q.mk_add, map_mul, map_add] at hP hM ⊢
  linear_combination hP - hM

/-- If both signs occur `B` times in a period, every `L ≥ B+1` gives
`Σ_{b≤Y} χ(b)/b ≥ 3/(8L)` through each cutoff `Y ≥ 4L²`.
Choosing `L = B+1` gives both the largest margin and the shortest cutoff. -/
theorem real_char_finite_reciprocal_margin_of_count (χp χm : PTm 2) {q t L Y : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hL : Γ ⊢[PRAAx] le (succ (ap2 (sumF χm) q t)) L)
    (hY : Γ ⊢[PRAAx] le (num 4 * square L) Y) :
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * L * T.neg) (num 8 * L * T.pos) := by
  let B := ap2 (sumF χm) q t
  let N := two * succ B
  let X := square N
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_two_mul _ (Common.one_le_succ B)
  have hX : Γ ⊢[PRAAx] le one X := Common.one_le_mul N N hN hN
  have hXY : Γ ⊢[PRAAx] le X Y :=
    le_trans (le_congr (.eqRefl _) (by dsimp only [square]; ipra_ring) (sq_le_sq (mul_le_mul_left two hL))) hY
  exact quadratic_margin_from_sums B L (fact Y) _ _ _ hL
    (real_char_smoothed_mass_lower χp χm hq hp hm hb h1P h1M hN)
    (real_char_smoothing_error_budget χp χm (Common.pos_of_one_le hq) hc hX (le_trans hX hXY))
    (real_char_reciprocal_split χp χm q t hXY)

/-- For a real character of mean zero, `Σ_{b≤Y} χ(b)/b ≥ 3/(8q)` after
clearing denominators, at every cutoff `Y ≥ 4q²`. -/
theorem real_char_finite_reciprocal_margin_of_mean (χp χm : PTm 2) {q t Y : PTm k}
    (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hY : Γ ⊢[PRAAx] le (num 4 * square q) Y) :
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * q * T.neg) (num 8 * q * T.pos) :=
  real_char_finite_reciprocal_margin_of_count χp χm (le_trans Common.one_le_two hq) hp hm hb h1P h1M hc
    (smoothing_count_cutoff hq (real_char_count_bound χp χm hb hc)) hY

/-- The factorial-cleared finite lower bound `Σ_{b≤Y} χ(b)/b ≥ 3/(8q)` for a real
character with a negative unit, valid at every cutoff `Y≥4q²`. -/
theorem real_char_finite_reciprocal_margin (χp χm : PTm 2) {u q t Y : PTm k}
    (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (huq : Γ ⊢[PRAAx] lt u q)
    (huP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero) (huM : Γ ⊢[PRAAx] inst2 χm u t ≐ one)
    (hY : Γ ⊢[PRAAx] le (num 4 * square q) Y) :
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * q * T.neg) (num 8 * q * T.pos) := by
  have mul := real_periodic_mul χp χm (le_trans Common.one_le_two hq) hp hm
  exact real_char_finite_reciprocal_margin_of_mean χp χm hq hp hm hb h1P h1M
    (real_char_period_cancel χp χm hq hu huq mul huP huM) hY

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
