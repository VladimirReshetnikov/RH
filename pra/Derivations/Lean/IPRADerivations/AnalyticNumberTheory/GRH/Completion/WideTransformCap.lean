import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OffAxisTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTransfer
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# The rotated window on the disk of radius two

Notation of `FinitePolePilotBox` and `OffAxisTest`: a positive finite Laplace quadrature with
weights `w_i ≥ 0` and Taylor arguments `a_i ≥ 0` over its first `N` nodes, read at the datum `x`;
its Taylor polynomial of degree `d` in the normalised leftward coordinate `h` is
`buffer weight argument d N x`, `F(h) = Σ_{j ≤ d} m_j h^j` with the moments
`m_j = Σ_{i<N} w_i a_i^j / j!`. For phases `c_i` the rotated polynomial is
`buffer (phasedWeight phase weight) argument d N x`, `F^c(h) = Σ_i c_i w_i E_{d+1}(a_i h)`; its
value at `h = 1` is the rotated window `X^c` of the off-axis test (`value_one`).

Positivity alone bounds `F^c` on the unit disk by the displacement-one window, and the germ cap
`|C| ≤ B` on the disk of radius four bounds that window by `2(B+1)`
(`FinitePolePilotBox.phase_cap`, `transform_bound`). This module widens the disk to radius two:

* `quarter_cap_of_rows`: if the moment table of the window against the germ `C` holds at
  precision `P` (`FinitePolePilotTransfer.coefficientRows`: `|m_j - c_j(C)| ≤ 8^j/2^P`), the germ
  has the cap `B` on the disk of radius four (so `|c_j(C)| ≤ B/4^j` by Cauchy) and
  `5(d+1) ≤ P`, then `m_j ≤ (B+1)/4^j` for every `j ≤ d`. (The payment is
  `B/4^j + 8^j/2^P ≤ (B+1)/4^j` iff `32^j ≤ 2^P`.)
* `rotated_column_dominated`: `|Σ_i c_i w_i a_i^j/j!| ≤ m_j` for phases of norm at most one.
* `disk_cap_of_quarter_caps`: a polynomial of degree `d` whose coefficients satisfy
  `|c_j| ≤ (B+1)/4^j` is bounded by `2(B+1)` on the disk `|h| ≤ 2`
  (`|c_j h^j| ≤ (B+1)/2^j`, summed geometrically).
* `wide_window_cap`: `|F(h)| ≤ 2(B+1)` for `|h| ≤ 2`; at `h = 2` this is the transform bound at
  displacement two, `Σ_i w_i E_{d+1}(2a_i) ≤ 2(B+1)`.
* `wide_phase_cap`: `|F^c(h)| ≤ 2(B+1)` for `|h| ≤ 2` and all phases of norm at most one: the
  rotated window is capped on the disk of radius two about every off-axis centre, with the same
  constant as at displacement one.
* `value_one`: `F^c(1) = X^c`, the shifted prefix of the rotated weights.

The precision `5(d+1) ≤ P` of the moment table is the one the continuation delivers at its last
stage (`NodeSourceChain.pos_observed_pole_contradiction` reads the table at `P` with
`5(d+1) ≤ P`); the inner-disk agreement at `P - (d+1)` that `transform_bound` consumes would not
pay displacement two.

Not proved here: nothing beyond the displayed hypotheses of each theorem (positivity of the
weights and arguments, the phase bounds, the germ cap and canonical coefficients, the moment table
at precision `P` with `5(d+1) ≤ P`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianPositiveRadiusFiniteSum (boundBy sum_bound)
open GaussianPositiveRealArithmetic (positive positive_multiply positiveTerms subst_positiveTerms)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (column columnBody columnSumBody column_entry column_sum_at)
open GaussianRationalHorner (canonical evaluate qmul qmul_canonical)
open GaussianRationalMetric (bounded comparison_of_cleared subst_bounded)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (power bound_congr bounded_product bounded_power)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotDisk (germ_circle)
open FinitePolePilotNode (explicit_radius)
open FinitePolePilotTransfer (coefficientRows subst_coefficientRows rows_at)
open OffAxisTest (phasedWeight phased_weight_at)
open PrimeRemainderCauchyScaledCircle (coefficient_bound)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderLaplaceCauchyMomentCaps (estimates estimatesAt cauchy_caps_from_coefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at evaluate_at subst_buffer)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyAt cauchy_at)
open PrimeRemainderPositiveLaplaceDisk (positive_moment disk_body_at)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry shiftedPrefix shifted_prefix_as_moments)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open PrimeRemainderTwoRadiusSum (decayingRows decaying_sum)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] theorem subst_phaseBounds {m : ℕ} (σ : Fin n → PTm m) (phase : PTm 2) (M x : PTm n) :
    (phaseBounds phase M x).subst σ = phaseBounds phase (Syn.subst σ M) (Syn.subst σ x) := by
  simp [phaseBounds,Syn.shift_subst,Syn.subst_shift]

/-! ### The moment cap `(B+1)/4^j` from the moment table at precision `5(d+1)` -/

private theorem radius_order (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (D*A) (C*B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A B)) (fstT (radiusPoint C D)) :=
  comparison_of_cleared _ _ _ _ B D hB hD
    (radius_real_representation A B hB) (radius_real_representation C D hD) h

/-- `B/4^j + 8^j/2^P ≤ (B+1)/4^j` when `5j ≤ P`. -/
theorem quarter_term_cap (B P j : PTm n) (hp : Γ ⊢[PRAAx] le (num 5*j) P) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (GaussianRationalHorner.qadd (radiusPoint B (unit (two*j))) (radiusPoint (unit (num 3*j)) (unit P))))
      (fstT (radiusPoint (B+one) (unit (two*j)))) := by
  let D := unit (two*j)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have first := radius_order B D B D hD hD (le_congr (mul_comm B D) (.eqRefl _) (le_refl (B*D)))
  have powers : Γ ⊢[PRAAx] D*unit (num 3*j) ≐ unit (num 5*j) :=
    (pw_add two (two*j) (num 3*j)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have second := radius_order (unit (num 3*j)) (unit P) one D (unit_positive P) hD
    (le_congr powers.eqSymm (one_mul _).eqSymm (pw_le_pw_exp Common.one_le_two hp))
  have r := (congrFst (radius_add_same B one D hD)).eqSymm.eqTrans (real_add _ _)
  exact rationalLE_congr (real_add _ _).eqSymm r.eqSymm (add_monotone _ _ _ _ first second)

private theorem four_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 4) j ≐ unit (two*j) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  exact (congrAp2 powF (.eqRefl _) four.eqSymm).eqTrans (pw_pow two two j)

/-- The two Cauchy estimates at one exponent `j ≤ d`: the germ coefficient from the cap on the
disk of radius four, and the moment table. -/
theorem estimate_at (weight argument : PTm 2) (N d x C B P j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] estimatesAt weight argument j N x C d B P := by
  have hc : Γ ⊢[PRAAx] canonical (coefficient C d j) := by
    ipra_elim hcan at j with [hj] using [canonicalCoefficients]
  have out := coefficient_bound C d j (num 4) one B one hC hj hc (Common.one_le_succ (num 3))
    (le_refl one) (le_refl one) (germ_circle C B germ)
  have hc₀ : Γ ⊢[PRAAx] pw (one : PTm n) j ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j
  exact .andI (bound_congr (.eqRefl _) ((congrMul hc₀ (.eqRefl B)).eqTrans (one_mul B))
      ((Common.mul_one_right _).eqTrans (four_power j)) out)
    (rows_at weight argument N d x C P j rows hj)

/-- **The quarter cap of the moments.** From the moment table at precision `P` against a germ
with the cap `B` on the disk of radius four, and `5(d+1) ≤ P`: `m_j ≤ (B+1)/4^j` for `j ≤ d`. -/
theorem quarter_cap_of_rows (weight argument : PTm 2) (N d x C B P j : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] rationalLE (fstT (column (matrix weight argument) j N x)) (fstT (radiusPoint (B+one) (unit (two*j)))) := by
  have est : Γ ⊢[PRAAx] estimates weight argument N (succ d) x C d B P := by
    unfold estimates
    ipra_enter [hj'] with [hC,hcan,germ,rows] using [subst_length,subst_canonicalCoefficients,subst_diskCap,
      subst_coefficientRows]
    exact estimate_at weight argument _ _ _ _ _ _ (var 0) hC hcan germ rows hj'
  have caps := cauchy_caps_from_coefficients weight argument N (succ d) x C d B P hw ha est
  have five : Γ ⊢[PRAAx] le (num 5*j) P := le_trans (mul_le_mul_left (num 5) (le_of_lt hj)) hP
  exact transitive (cauchy_at weight argument N (succ d) x B P j caps hj) (quarter_term_cap B P j five)

/-! ### Rotated moments are dominated by the positive moments -/

private theorem matrix_entry (weight argument : PTm 2) (i j x : PTm n) :
    inst3 (matrix weight argument) i j x = entry weight argument i j x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

private theorem times_unit (z c : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] boundBy c c) :
    Γ ⊢[PRAAx] boundBy (qmul z c) c := by
  let A := GaussianPositiveRealArithmetic.numerator (fstT c)
  let D := RationalSupMetric.denominatorOf (fstT c)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT c)
  exact .andI hc.andE₁ (bound_congr (.eqRefl _) (one_mul A) (one_mul D)
    (bounded_product z c one one A D (le_refl one) hD hz hc.andE₂))

private theorem rotated_entry_bound (phase weight argument : PTm 2) (i j x : PTm n)
    (hwi : Γ ⊢[PRAAx] positive (inst2 weight i x)) (hai : Γ ⊢[PRAAx] positive (inst2 argument i x))
    (hci : Γ ⊢[PRAAx] bounded (inst2 phase i x) one one) :
    Γ ⊢[PRAAx] boundBy (inst2 (columnBody (matrix (phasedWeight phase weight) argument)) i (pairT j x))
      (inst2 (columnBody (matrix weight argument)) i (pairT j x)) := by
  have he : Γ ⊢[PRAAx] positive (entry weight argument i j x) :=
    positive_multiply _ _ hwi (positive_coefficient _ _ hai)
  have ce : Γ ⊢[PRAAx] canonical (entry weight argument i j x) := qmul_canonical _ _
  have core := times_unit (inst2 phase i x) _ hci (positive_self_radius _ he ce)
  have rot : Γ ⊢[PRAAx] entry (phasedWeight phase weight) argument i j x ≐
      qmul (inst2 phase i x) (entry weight argument i j x) := by
    unfold entry
    rw [phased_weight_at]
    exact qmul_associative _ _ _
  have left := column_entry (Γ := Γ) (matrix (phasedWeight phase weight) argument) i j x
  have right := column_entry (Γ := Γ) (matrix weight argument) i j x
  rw [matrix_entry] at left right
  exact GaussianPositiveRadiusFiniteSum.bound_congr (left.eqTrans rot).eqSymm right.eqSymm core

/-- `|Σ_i c_i w_i a_i^j/j!| ≤ Σ_i w_i a_i^j/j!` for phases of norm at most one. -/
theorem rotated_column_dominated (phase weight argument : PTm 2) (j N x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hc : Γ ⊢[PRAAx] phaseBounds phase N x) :
    Γ ⊢[PRAAx] boundBy (column (matrix (phasedWeight phase weight) argument) j N x)
      (column (matrix weight argument) j N x) := by
  unfold column
  exact sum_bound _ _ N _ _ (.allI (.impI (by
    simpa only [Syn.shift,subst_pairT] using rotated_entry_bound phase weight argument (var 0) (Syn.shift j)
      (Syn.shift x) (hw.allOpen.wk.impE Prf.hyp0) (ha.allOpen.wk.impE Prf.hyp0) (hc.allOpen.wk.impE Prf.hyp0))))

/-! ### A polynomial with quarter-decaying coefficients on the disk of radius two -/

/-- `|c_j(R)| ≤ (B+1)/4^j` for every `j ≤ d`. -/
def quarterCaps (R d B : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d)) ⟶
    bounded (coefficient (Syn.shift R) (Syn.shift d) (var 0)) (Syn.shift B+one) (unit (two*var 0)))
ipra_subst quarterCaps [Syn.shift_subst,Syn.subst_shift]

theorem quarter_at (R d B j : PTm n) (h : Γ ⊢[PRAAx] quarterCaps R d B) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (coefficient R d j) (B+one) (unit (two*j)) := by
  ipra_elim h at j with [hj] using [quarterCaps]

private theorem quarter_term (R d B h j : PTm n) (caps : Γ ⊢[PRAAx] quarterCaps R d B)
    (hh : Γ ⊢[PRAAx] bounded h two one) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data R d h)) (B+one) (one*unit j) := by
  have cj := quarter_at R d B j caps hj
  have pj : Γ ⊢[PRAAx] bounded (power h j) (unit j) (pw one j) := bounded_power h two one j (le_refl one) hh
  have hone : Γ ⊢[PRAAx] le one (pw (one : PTm n) j) := GaussianPolynomialPerturbation.power_positive one j (le_refl one)
  have prod := bounded_product _ _ _ _ _ _ (unit_positive (two*j)) hone cj pj
  have e2 : Γ ⊢[PRAAx] unit (two*j) ≐ unit j*unit j :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*j ≐ j+j) (.eqRefl two)).eqTrans (pw_add two j j)
  have e1 : Γ ⊢[PRAAx] pw (one : PTm n) j ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j
  have hrad : Γ ⊢[PRAAx] le ((B+one)*unit j*(one*unit j)) ((B+one)*(unit (two*j)*pw one j)) :=
    le_congr (by ipra_ring) ((congrMul (.eqRefl (B+one)) (congrMul e2 e1)).eqTrans (by ipra_ring)).eqSymm
      (le_refl ((B+one)*(unit j*unit j)))
  exact bound_congr (term_body_at R d h j).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (unit_positive _) hone)
      (GaussianRationalHorner.positive_product _ _ (le_refl one) (unit_positive j)) hrad prod)

private theorem quarter_point (R d B h : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (caps : Γ ⊢[PRAAx] quarterCaps R d B) (hh : Γ ⊢[PRAAx] bounded h two one) :
    Γ ⊢[PRAAx] bounded (evaluate R h) (two*(B+one)) one := by
  have rows : Γ ⊢[PRAAx] decayingRows termBody (succ d) (GaussianRationalPowerExpansion.data R d h) (B+one) one := by
    unfold decayingRows
    ipra_enter [hj] with [caps,hh] using [subst_quarterCaps,GaussianRationalPowerExpansion.subst_data]
    exact quarter_term _ _ _ _ (var 0) caps hh hj
  exact bound_congr (evaluate_power_sum R d h hR).eqSymm (.eqRefl _) (.eqRefl _)
    (decaying_sum termBody (succ d) (GaussianRationalPowerExpansion.data R d h) (B+one) one (le_refl one) rows)

/-- **Disk of radius two.** A polynomial of degree `d` with `|c_j| ≤ (B+1)/4^j` is bounded by
`2(B+1)` on `|h| ≤ 2`. -/
theorem disk_cap_of_quarter_caps (R d B : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (caps : Γ ⊢[PRAAx] quarterCaps R d B) :
    Γ ⊢[PRAAx] diskCap R two one (two*(B+one)) one := by
  unfold diskCap
  ipra_enter [hh] with [hR,caps] using [subst_length,subst_quarterCaps]
  exact quarter_point _ _ _ (var 0) hR caps hh

/-! ### The positive and the rotated window on the disk of radius two -/

/-- The coefficients of the positive Taylor polynomial have the quarter cap. -/
theorem positive_quarter_caps (weight argument : PTm 2) (N d x C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P) :
    Γ ⊢[PRAAx] quarterCaps (buffer weight argument d N x) d B := by
  unfold quarterCaps
  ipra_enter [hj] with [hw,ha,hC,hcan,germ,rows,hP] using [subst_positiveTerms,subst_length,
    subst_canonicalCoefficients,subst_diskCap,subst_coefficientRows,subst_buffer]
  let Δ := lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift
  let col := column (matrix weight argument) (var 0) (Syn.shift N) (Syn.shift x)
  have self : Δ ⊢[PRAAx] boundBy col col :=
    positive_self_radius col (positive_moment weight argument (var 0) _ _ hw ha) (sum_canonical _ _ _)
  exact bound_congr (coefficient_at weight argument _ _ _ (var 0) hj).eqSymm (.eqRefl _) (.eqRefl _)
    (explicit_radius _ _ _ _ self (unit_positive _)
      (quarter_cap_of_rows weight argument _ _ _ _ _ _ (var 0) hw ha hC hcan germ rows hP hj))

/-- The coefficients of the rotated Taylor polynomial have the quarter cap. -/
theorem rotated_quarter_caps (phase weight argument : PTm 2) (N d x C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase N x) :
    Γ ⊢[PRAAx] quarterCaps (buffer (phasedWeight phase weight) argument d N x) d B := by
  unfold quarterCaps
  ipra_enter [hj] with [hw,ha,hC,hcan,germ,rows,hP,hc] using [subst_positiveTerms,subst_length,
    subst_canonicalCoefficients,subst_diskCap,subst_coefficientRows,subst_buffer,subst_phaseBounds]
  exact bound_congr (coefficient_at _ argument _ _ _ (var 0) hj).eqSymm (.eqRefl _) (.eqRefl _)
    (explicit_radius _ _ _ _ (rotated_column_dominated phase weight argument (var 0) _ _ hw ha hc) (unit_positive _)
      (quarter_cap_of_rows weight argument _ _ _ _ _ _ (var 0) hw ha hC hcan germ rows hP hj))

/-- **The window at displacement up to two.** `|F(h)| ≤ 2(B+1)` for `|h| ≤ 2`; at `h = 2` this is
`Σ_i w_i E_{d+1}(2 a_i) ≤ 2(B+1)`. -/
theorem wide_window_cap (weight argument : PTm 2) (N d x C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N x) two one (two*(B+one)) one :=
  disk_cap_of_quarter_caps _ d B (buffer_length weight argument d N x)
    (positive_quarter_caps weight argument N d x C B P hw ha hC hcan germ rows hP)

/-- **The rotated window on the disk of radius two.** For phases of norm at most one,
`|Σ_i c_i w_i E_{d+1}(a_i h)| ≤ 2(B+1)` for `|h| ≤ 2`. -/
theorem wide_phase_cap (phase weight argument : PTm 2) (N d x C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase N x) :
    Γ ⊢[PRAAx] diskCap (buffer (phasedWeight phase weight) argument d N x) two one (two*(B+one)) one :=
  disk_cap_of_quarter_caps _ d B (buffer_length _ argument d N x)
    (rotated_quarter_caps phase weight argument N d x C B P hw ha hC hcan germ rows hP hc)

/-! ### The value at displacement one -/

/-- The Taylor polynomial of a quadrature at `h = 1` is its shifted prefix. -/
theorem value_one (weight argument : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N x) qone ≐ shiftedPrefix weight argument N (succ d) x := by
  refine (evaluate_at weight argument d N x qone).eqTrans
    (Prf.eqTrans ?_ (shifted_prefix_as_moments weight argument N (succ d) x).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
  let m := matrix weight argument
  let c := column m (var 0) (Syn.shift N) (Syn.shift x)
  have read := disk_body_at (Γ := Δ) weight argument (var 0) (Syn.shift N) (Syn.shift x) qone
  have unitPower : Δ ⊢[PRAAx] power qone (var 0) ≐ qone := GaussianRationalRoundedPower.qone_power (var 0)
  have times : Δ ⊢[PRAAx] qmul (power qone (var 0)) c ≐ c :=
    (qmul_congr unitPower (.eqRefl c)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans (qmul_one_right c (sum_canonical _ _ _)))
  have col := column_sum_at (Γ := Δ) m (var 0) (Syn.shift N) (Syn.shift x)
  simpa only [Δ,m,c,Syn.shift,PrimeRemainderPositiveLaplaceDisk.subst_diskData,subst_pairT,
    GaussianRationalSyntheticDivision.subst_qone] using read.eqTrans (times.eqTrans col.eqSymm)

/-- The rotated polynomial at `h = 1` is the rotated window of the off-axis test. -/
theorem rotated_value_one (phase weight argument : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer (phasedWeight phase weight) argument d N x) qone ≐
      shiftedPrefix (phasedWeight phase weight) argument N (succ d) x :=
  value_one _ argument d N x

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformCap
