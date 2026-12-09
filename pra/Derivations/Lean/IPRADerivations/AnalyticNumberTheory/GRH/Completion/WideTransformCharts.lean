import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformChain

/-!
# Vertical charts of the rotated window

The rotated window of the off-axis test is read at a vertical chain of centres `iτ_t`
(`t = 0, 1, …`). At the stage `t` the phases are a program `phases` read at the node `i` and the
datum `(t, X)` (`c_i(t) ≈ e^{iτ_t a_i}`), the weights and arguments of the final quadrature are read
through `X` (`lift`), and the chart of the rotated window is its Taylor polynomial in the vertical
chart coordinate `z`, `h = 2i·z`:

  `W_t(z) = F^{c(t)}(2i z)`,   `windowChart phases w a Nw Dg` at `(t, p, X)`.

With the chart conventions of `WideTransformPair` (outer cap on `|z| ≤ 3/4`, next centre at
`z = 1/2`), consecutive centres are one unit apart in `h` (`τ_{t+1} = τ_t + 1`), and the outer
disk of a chart is `|h| ≤ 3/2`, inside the disk of radius two of `WideTransformCap`.

* `chartScale = 2i`, `exitTurn = -i`, with `|2i| ≤ 2`, `|-i| ≤ 1`, and the exit identity
  `2i · (-i) · (8/2 + 0/2)/8 = 1` (`exit_point`): the point `z = -i·(4+0)/8` of the last vertical
  chart is the point `h = 1` (displacement one) of the rotated window.
* `lift_column`, `lift_positive`, `lift_rows`: the lifted quadrature at the datum `(t, X)` has the
  moments, the positivity and the moment table of the final quadrature at `X`.
* `window_chart_cap`: `|W_t| ≤ A` on `|z| ≤ 3/4` for every `A ≥ 2(B+1)`, from the final moment
  table at precision `P ≥ 5(d+1)`, the germ cap `B` on the disk of radius four, positivity, and
  phases of norm at most one at the stage `t` (`WideTransformCap.wide_phase_cap`).

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformCharts

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code normSq)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_multiply radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianPositiveRealArithmetic (positive_congr positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalHorner (evaluate qadd qmul ofGaussian ofGaussian_represents qmul_canonical qmul_represents
  represents_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation subst_dilated)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open FinitePolePilotTransfer (coefficientRows subst_coefficientRows rows_at)
open OffAxisTest (phasedWeight)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length subst_buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry)
open WideTransformCap (wide_phase_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants `2i` and `-i` -/

/-- The chart scale `2i`: the chart coordinate `z` is `h = 2i z`. -/
def chartScale : PTm n := ofGaussian (code (ZT.ofNat zero) (ZT.ofNat two)) one

/-- The turn `-i` of the exit from the last vertical chart. -/
def exitTurn : PTm n := ofGaussian (code (ZT.ofNat zero) (ZT.ofNat zero-ZT.ofNat one)) one

@[simp] theorem subst_chartScale {m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (chartScale : PTm n) = chartScale := by
  simp [chartScale]

theorem chart_scale_bound : Γ ⊢[PRAAx] bounded (chartScale : PTm n) two one := by
  have hn : Γ ⊢[PRAAx] normSq (code (ZT.ofNat zero) (ZT.ofNat two) : PTm n) ≐ two*two := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval]
    simp only [eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr (hn.eqSymm.eqTrans (by ipra_ring)) (by ipra_ring) (le_refl (two*two)))

theorem exit_turn_bound : Γ ⊢[PRAAx] bounded (exitTurn : PTm n) one one := by
  have hn : Γ ⊢[PRAAx] normSq (code (ZT.ofNat zero) (ZT.ofNat zero-ZT.ofNat one) : PTm n) ≐ one := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval]
    simp only [eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_sub]
    ipra_simps
    ring
  exact bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr (hn.eqSymm.eqTrans (by ipra_ring)) (by ipra_ring) (le_refl one))

/-- `2i · (-i) = 2`. -/
theorem scale_turn : Γ ⊢[PRAAx] qmul (chartScale : PTm n) exitTurn ≐ radiusPoint two one := by
  let a : PTm n := code (ZT.ofNat zero) (ZT.ofNat two)
  let b : PTm n := code (ZT.ofNat zero) (ZT.ofNat zero-ZT.ofNat one)
  have ra := ofGaussian_represents (Γ := Γ) a one (le_refl one)
  have rb := ofGaussian_represents (Γ := Γ) b one (le_refl one)
  have hs := qmul_represents _ _ a b one one (le_refl _) (le_refl _) ra rb
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul a b) (radiusNumerator two) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [a,b,radiusNumerator,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,eval_re_code,eval_im_code,
        ZT.toZ_sub,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact GaussianRationalHorner.cleared_input_exact _ _ one (qmul_canonical _ _) (le_refl one)
    (represents_congr (.eqRefl _) he (one_mul one) hs)

/-- The point `0/2` used as the displacement `v` at the exit. -/
def exitShift : PTm n := radiusPoint zero two

theorem exit_shift_bound : Γ ⊢[PRAAx] bounded (exitShift : PTm n) one one :=
  bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one) (le_of_eq_add (d := two) (by ipra_ring))
    (radius_bounded zero two Common.one_le_two)

/-- The exit point of the last vertical chart: `-i · (8/2 + 0/2)/8`. -/
def exitPoint : PTm n :=
  qmul exitTurn (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) exitShift))

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

/-- **The exit identity** `2i · exitPoint = 1`. -/
theorem exit_point : Γ ⊢[PRAAx] qmul (chartScale : PTm n) exitPoint ≐ qone := by
  have h1 : Γ ⊢[PRAAx] qadd (radiusPoint (num 8) two) (exitShift : PTm n) ≐ radiusPoint (num 8+zero) two :=
    radius_add_same (num 8) zero two Common.one_le_two
  have h2 : Γ ⊢[PRAAx] qmul (radiusPoint one (num 8)) (radiusPoint (num 8+zero) two) ≐
      radiusPoint (one*(num 8+zero)) (num 8*two) :=
    radius_multiply one (num 8) (num 8+zero) two eight_positive Common.one_le_two
  have h3 : Γ ⊢[PRAAx] radiusPoint (one*(num 8+zero)) (num 8*two) ≐ (radiusPoint one two : PTm n) :=
    (radius_congr (by ipra_ring) (by ipra_ring)).eqTrans (radius_rescale one two (num 8) Common.one_le_two eight_positive)
  have half : Γ ⊢[PRAAx] qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (exitShift : PTm n)) ≐
      radiusPoint one two :=
    (qmul_congr (.eqRefl _) h1).eqTrans (h2.eqTrans h3)
  have h5 : Γ ⊢[PRAAx] qmul (radiusPoint two one) (radiusPoint one two) ≐ (radiusPoint (two*one) (one*two) : PTm n) :=
    radius_multiply two one one two (le_refl one) Common.one_le_two
  have h6 : Γ ⊢[PRAAx] radiusPoint (two*one) (one*two) ≐ (radiusPoint one one : PTm n) :=
    (radius_congr (by ipra_ring) (.eqRefl _)).eqTrans (radius_rescale one one two (le_refl one) Common.one_le_two)
  have h7 : Γ ⊢[PRAAx] (radiusPoint one one : PTm n) ≐ qone := .eqRefl _
  unfold exitPoint
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr scale_turn half).eqTrans (h5.eqTrans (h6.eqTrans h7)))

/-! ### The lifted quadrature -/

/-- A program of the node and the datum `X`, read at the node and the datum `(t, X)`. -/
def lift (f : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] f

theorem lift_at (f : PTm 2) (i Y : PTm n) : inst2 (lift f) i Y = inst2 f i (sndT Y) := by
  simp only [lift,inst2,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k <;> simp

theorem lift_eq (f : PTm 2) (i t X : PTm n) : Γ ⊢[PRAAx] inst2 (lift f) i (pairT t X) ≐ inst2 f i X := by
  rw [lift_at]
  exact congrInst2 f (.eqRefl _) (snd_pair t X)

private theorem matrix_entry (weight argument : PTm 2) (i j x : PTm n) :
    inst3 (matrix weight argument) i j x = entry weight argument i j x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem lift_matrix (w a : PTm 2) (i j Y : PTm n) :
    inst3 (matrix (lift w) (lift a)) i j Y = inst3 (matrix w a) i j (sndT Y) := by
  rw [matrix_entry,matrix_entry]
  simp only [entry,lift_at]

private theorem lift_entry (w a : PTm 2) (i j t X : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (matrix (lift w) (lift a))) i (pairT j (pairT t X)) ≐
      inst2 (columnBody (matrix w a)) i (pairT j X) := by
  have left := column_entry (Γ := Γ) (matrix (lift w) (lift a)) i j (pairT t X)
  rw [lift_matrix] at left
  exact left.eqTrans ((congrInst3 (matrix w a) (.eqRefl _) (.eqRefl _) (snd_pair t X)).eqTrans
    (column_entry (matrix w a) i j X).eqSymm)

/-- The lifted moments are the moments of the final quadrature. -/
theorem lift_column (w a : PTm 2) (j N t X : PTm n) :
    Γ ⊢[PRAAx] column (matrix (lift w) (lift a)) j N (pairT t X) ≐ column (matrix w a) j N X := by
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_pairT] using
    lift_entry (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) w a (var 0) (Syn.shift j) (Syn.shift t) (Syn.shift X)

theorem lift_positive (f : PTm 2) (N t X : PTm n) (h : Γ ⊢[PRAAx] positiveTerms f N X) :
    Γ ⊢[PRAAx] positiveTerms (lift f) N (pairT t X) := by
  refine .allI (.impI ?_)
  have e := lift_eq (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) f (var 0) (Syn.shift t) (Syn.shift X)
  simpa only [Syn.shift,subst_pairT] using positive_congr e.eqSymm (h.allOpen.wk.impE Prf.hyp0)

theorem lift_rows (w a : PTm 2) (N d t X C P : PTm n) (rows : Γ ⊢[PRAAx] coefficientRows w a N d X C P) :
    Γ ⊢[PRAAx] coefficientRows (lift w) (lift a) N d (pairT t X) C P := by
  unfold coefficientRows
  ipra_enter [hj] with [rows] using [subst_coefficientRows,subst_pairT]
  exact distance_congr (lift_column w a (var 0) _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (rows_at w a _ _ _ _ _ (var 0) rows hj)

/-! ### The chart of the rotated window and its cap -/

/-- The Taylor polynomial of the rotated window at the stage `t`, at the datum `X`. -/
def rotatedPolynomial (phases w a : PTm 2) (N d t X : PTm n) : PTm n :=
  buffer (phasedWeight phases (lift w)) (lift a) d N (pairT t X)
ipra_subst rotatedPolynomial [subst_buffer]

/-- A program of the datum read in the variables `(stage, demand, datum)`. -/
def onDatum (f : PTm 1) : PTm 3 := Syn.subst ![var 2] f

theorem on_datum (f : PTm 1) (t p X : PTm n) : inst3 (onDatum f) t p X = inst1 f X := by
  simp only [onDatum,inst3,inst1,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k
  simp

/-- **The vertical chart of the rotated window** in the variables `(stage, demand, datum)`:
`W_t(z) = F^{c(t)}(2i z)`. -/
def windowChart (phases w a : PTm 2) (Nw Dg : PTm 1) : PTm 3 :=
  dilated (buffer (phasedWeight phases (lift w)) (lift a) (onDatum Dg) (onDatum Nw) (pairT (var 0) (var 2)))
    (onDatum Dg) chartScale

theorem window_chart_at (phases w a : PTm 2) (Nw Dg : PTm 1) (t p X : PTm n) :
    inst3 (windowChart phases w a Nw Dg) t p X =
      dilated (rotatedPolynomial phases w a (inst1 Nw X) (inst1 Dg X) t X) (inst1 Dg X) chartScale := by
  have hd := on_datum (n := n) Dg t p X
  have hN := on_datum (n := n) Nw t p X
  simp only [inst3] at hd hN
  simp only [windowChart,rotatedPolynomial,inst3,subst_dilated,subst_buffer,subst_pairT,subst_chartScale,hd,hN,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

private theorem chart_point (R d A' A z : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (capR : Γ ⊢[PRAAx] diskCap R two one A' one) (hA : Γ ⊢[PRAAx] le A' A)
    (hz : Γ ⊢[PRAAx] bounded z (num 3) (num 4)) :
    Γ ⊢[PRAAx] bounded (evaluate (dilated R d chartScale) z) A one := by
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := le_of_eq_add (d := num 3) (by ipra_ring)
  have hs : Γ ⊢[PRAAx] bounded (qmul chartScale z) two one :=
    bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (le_refl one) four) (le_refl one)
      (le_of_eq_add (d := two) (by ipra_ring))
      (bounded_product _ _ two one (num 3) (num 4) (le_refl one) four chart_scale_bound hz)
  exact bound_congr (dilation_evaluation R d chartScale z hR).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one hA)
      (disk_cap_at R two one A' one _ capR hs))

/-- **The cap of the vertical chart.** For `A ≥ 2(B+1)`: `|W_t| ≤ A` on `|z| ≤ 3/4`. -/
theorem window_chart_cap (phases w a : PTm 2) (N d t X C B P A : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w N X) (ha : Γ ⊢[PRAAx] positiveTerms a N X)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows w a N d X C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phases N (pairT t X))
    (hA : Γ ⊢[PRAAx] le (two*(B+one)) A) :
    Γ ⊢[PRAAx] diskCap (dilated (rotatedPolynomial phases w a N d t X) d chartScale) (num 3) (num 4) A one := by
  have capR := wide_phase_cap phases (lift w) (lift a) N d (pairT t X) C B P (lift_positive w N t X hw)
    (lift_positive a N t X ha) hC hcan germ (lift_rows w a N d t X C P rows) hP hc
  have hR : Γ ⊢[PRAAx] length (rotatedPolynomial phases w a N d t X) ≐ succ d := buffer_length _ _ _ _ _
  unfold diskCap
  ipra_enter [hz] with [hR,capR,hA] using [subst_length,subst_diskCap,subst_dilated,subst_chartScale]
  exact chart_point _ _ _ _ (var 0) hR capR hA hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformCharts
