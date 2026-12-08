import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferRounding

/-!
# The guards of the rounded vertex

Notation of `PrimeWindowTowerTransferRounding`: `w` is a Gaussian rational of absolute value `1`,
`E = circleDen X w = X·rawDen w`, and `(a, j) = (realIndex X b w, imagIndex X b H w)` are the
indices of the vertex `roundedVertex J X b H w` of the mesh `1/b` next to `z = c + w/X`.

`deepRight X g w` is the quantifier-free formula `E + g·reNeg w ≤ g·rePos w`, that is,
`Re w ≥ X/g`, or `Re(z - c) ≥ 1/g`.

The guards of `PrimeWindowTowerScheduleClassSum.newman_function_within_tower` at the rounded
vertex:

* `rounded_vertex_canonical`: the vertex is a canonical Gaussian rational (`1 ≤ b`);
* `real_index_le`: `a ≤ 3·b` (`1 ≤ X`, `1 ≤ b`);
* `imag_index_lt`: `j < 2·(b·H)` (`2 ≤ X`, `1 ≤ b`, `1 ≤ H`);
* `rounded_vertex_within`: `withinAxis b H a j N` (`2·N ≤ X`, `4·N ≤ b`, `1 ≤ N`, `1 ≤ H`);
* `real_index_gt`: `b < a`, under `deepRight X g w` and `1 ≤ g`;
* `rounded_vertex_gap`: `gap g a b`, under `deepRight X g w` and `1 ≤ g`;
* `rounded_vertex_outside`: `outsideAxis b H a j g`, under `deepRight X g w` and `1 ≤ g`.

No guard is a hypothesis of another statement of this module, and the three statements under
`deepRight` do not use the absolute value of `w`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (canonical canonical_pair)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded_to_cleared distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeWindowTowerContourFunction (circlePoint circle_point_near)
open PrimeWindowTowerPrincipalColumn (displacement_represents outsideAxis)
open PrimeWindowTowerTransferRounding
open QuadraticRightBoxGrid (centeredVertex)
open RationalIntegerNormalization (normalize)
open RationalNormalForm (normalize_well_formed)
open RawCharacterDyadicRate (gap)
open RetainedAxisGridDistance (axisDisplacement withinAxis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The rounded vertex is canonical.** -/
theorem rounded_vertex_canonical (J X b H w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] canonical (roundedVertex J X b H w) :=
  canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)

/-- **The real index is at most `3·b`.** -/
theorem real_index_le (X b w : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (realIndex X b w) (num 3*b) := by
  have hE := circle_den_positive (Γ := Γ) X w hX
  have hDE := den_le_circle (Γ := Γ) X w hX
  have up := re_upper (Γ := Γ) w hu
  have da := real_division (Γ := Γ) X b w hX
  have scaled : Γ ⊢[PRAAx] le (circleDen X w*realIndex X b w) (circleDen X w*(num 3*b)) := by
    ipra_le 𝔞 b * sl hDE + 𝔞 b * sl up + sl hb * 𝔞 (circleDen X w) + 𝔞 (realRemainder X b w)
      with natEq (real_numerator_eq X b w hX hu) + natEq da.andE₁
  exact Common.mul_cancel_le hE scaled

/-- **The imaginary index is below `2·(b·H)`.** -/
theorem imag_index_lt (X b H w : PTm n) (hX : Γ ⊢[PRAAx] le two X) (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] le one H) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] lt (imagIndex X b H w) (two*(b*H)) := by
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX
  have hE := circle_den_positive (Γ := Γ) X w hX1
  have hD := raw_den_positive (Γ := Γ) w
  have up := im_upper (Γ := Γ) w hu
  have small : Γ ⊢[PRAAx] le (succ (imagNumerator X b H w)) (circleDen X w*(two*(b*H))) := by
    ipra_le 𝔞 b * sl up + 𝔞 b * 𝔞 (rawDen w) * sl hH * 𝔞 X + 𝔞 b * 𝔞 (rawDen w) * sl hX +
        sl hb * 𝔞 (rawDen w) + sl hD
      using (have e := natEq (imag_numerator_eq X b H w hX1 hH hu)
             simp only [circleDen] at e ⊢
             ipra_simps
             linear_combination e)
  exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le hE) small

/-- **The rounded vertex is within `1/N` of the pole.** -/
theorem rounded_vertex_within (J X b H N w : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le (two*N) X) (hb : Γ ⊢[PRAAx] le (num 4*N) b)
    (hH : Γ ⊢[PRAAx] le one H) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] withinAxis b H (realIndex X b w) (imagIndex X b H w) N := by
  have hX1 : Γ ⊢[PRAAx] le one X := by ipra_le 2 * sl hN + 1 + sl hX
  have hb1 : Γ ⊢[PRAAx] le one b := by ipra_le 4 * sl hN + 3 + sl hb
  have near := rounded_vertex_near J X b H w hX1 hb1 hH hu
  have circle := circle_point_near J X w hX1 hu
  have tri := distance_triangle _ _ _ two b one X hb1 hX1 near circle
  have pay : Γ ⊢[PRAAx] le ((two*X+one*b)*N) (one*(b*X)) := by
    ipra_le sl hb * sl hX + sl hb * 𝔞 N + 2 * 𝔞 N * sl hX
  have close : Γ ⊢[PRAAx] distanceBounded (roundedVertex J X b H w)
      (centeredVertex J one zero one zero) one N :=
    distance_radius_mono _ _ _ _ one N (Common.one_le_mul _ _ hb1 hX1) hN pay tri
  have cleared := bounded_to_cleared _ _ b one N hb1 hN
    (displacement_represents J b H (realIndex X b w) (imagIndex X b H w) hb1) close
  exact le_congr (.eqRefl _) (by ipra_ring) cleared

/-! ## Deep in the right half plane -/

/-- `Re w ≥ X/g`: the point `c + w/X` has real part at least `1 + 1/g`. -/
def deepRight (X g w : PTm n) : Fm PTm n :=
  le (circleDen X w+g*reNeg w) (g*rePos w)

/-- Under `deepRight` the real part of `w` is nonnegative. -/
theorem deep_sign (X g w : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (deep : Γ ⊢[PRAAx] deepRight X g w) : Γ ⊢[PRAAx] le (reNeg w) (rePos w) :=
  Common.mul_cancel_le hg (le_trans (le_add_left _ _) deep)

/-- The numerator of the real index without truncated subtraction, under `deepRight`. -/
theorem deep_numerator_eq (X g b w : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (deep : Γ ⊢[PRAAx] deepRight X g w) :
    Γ ⊢[PRAAx] b*circleDen X w+b*rePos w ≐ b*reNeg w+realNumerator X b w :=
  eq_add_of_le (le_trans (mul_le_mul_left b (deep_sign X g w hg deep)) (le_add_left _ _))

/-- **The real index exceeds `b`.** -/
theorem real_index_gt (X g b w : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hg : Γ ⊢[PRAAx] le one g)
    (deep : Γ ⊢[PRAAx] deepRight X g w) :
    Γ ⊢[PRAAx] lt b (realIndex X b w) := by
  have hE := circle_den_positive (Γ := Γ) X w hX
  have sign := deep_sign X g w hg deep
  have below : Γ ⊢[PRAAx] le (circleDen X w*b) (realNumerator X b w) := by
    ipra_le 𝔞 b * sl sign with natEq (deep_numerator_eq X g b w hg deep)
  exact Order.succ_le_succ (Division.le_quo_of_mul_le (Common.pos_of_one_le hE) below)

/-- **The gap of the rounded vertex.** -/
theorem rounded_vertex_gap (X g b w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hg : Γ ⊢[PRAAx] le one g) (deep : Γ ⊢[PRAAx] deepRight X g w) :
    Γ ⊢[PRAAx] gap g (realIndex X b w) b := by
  have hE := circle_den_positive (Γ := Γ) X w hX
  have da := real_division (Γ := Γ) X b w hX
  have scaled : Γ ⊢[PRAAx]
      le (circleDen X w*(succ g*b)) (circleDen X w*(g*realIndex X b w)) := by
    ipra_le 𝔞 b * sl deep + 𝔞 g * (sl da.andE₂ + 1)
      with 𝔞 g * natEq (deep_numerator_eq X g b w hg deep) + 𝔞 g * natEq da.andE₁
  exact .andI (le_of_lt (real_index_gt X g b w hX hg deep)) (Common.mul_cancel_le hE scaled)

/-- **The rounded vertex is at distance at least `1/g` from the pole.** -/
theorem rounded_vertex_outside (X g b H w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hg : Γ ⊢[PRAAx] le one g) (deep : Γ ⊢[PRAAx] deepRight X g w) :
    Γ ⊢[PRAAx] outsideAxis b H (realIndex X b w) (imagIndex X b H w) g := by
  have far := (rounded_vertex_gap X g b w hX hg deep).andE₂
  have im := sq_nat (Γ := Γ) (⟨imagIndex X b H w, b*H⟩ : ZT n)
  rw [ZT.toZ_sq] at im
  unfold outsideAxis axisDisplacement
  ipra_le sl far * (sl far + 2 * 𝔞 b) +
      𝔞 g ^ 2 * 𝔞 (ad (imagIndex X b H w) (b*H)*ad (imagIndex X b H w) (b*H))
    using (rw [normSq_code]
           simp only [ZT.toZ] at im ⊢
           ipra_simps
           linear_combination Groth.ι (Q.mk Γ g) ^ 2 * im)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferVertex
