import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddSpatialContinuity
import IPRADerivations.Analysis.Integration.CompactGrids.Splits.GaussianCompactZeroWidth
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! Uniform finite continuity of the odd periodic Gaussian between
arbitrary nodes of the same fundamental interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodizationIncrement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierOddSpatialContinuity (first_weight_increment)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerExponentCompactBounds (fraction_bound negative_distance)
open GaussianFourierOddPeriodization
  (firstWeight subst_firstWeight paired pairedBody paired_at rowData subst_rowData period)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalFiniteSum (sum sum_shift_first)
open GaussianRationalHorner (positive_product qadd qzero qmul_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qmul_congr qmul_zero_left)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianUniformFiniteSumBound (uniform_sum_bound)
open MetricTactics (bounded_difference_same bounded_sum_same)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded qsub)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded qsum_compile_sub qsum_read_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stepError (p c d P K u : PTm n) : PTm n :=
  K*(num 16*c*K*u*unit p+num 14*d*P)+two*u*(d*unit p)
ipra_subst stepError [subst_unit]

def incrementError (p c d P K u : PTm n) : PTm n :=
  K*(two*stepError p c d P K u)

def incrementUnits (p d P : PTm n) : PTm n := P*(d*unit p)

ipra_subst incrementError [subst_stepError]
ipra_subst incrementUnits [subst_unit]

private theorem first_weight_index (p P c d : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] firstWeight p a P c d ≐ firstWeight p b P c d := by
  ipra_congr (firstWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl p, eq, .eqRefl P, .eqRefl c, .eqRefl d] using [subst_firstWeight]

private theorem paired_increment (p c d P K k r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] lt k K) (range : Γ ⊢[PRAAx] le (r+u) P) :
    Γ ⊢[PRAAx] distanceBounded (paired p c d P k (r+u)) (paired p c d P k r)
      (two*stepError p c d P K u) (incrementUnits p d P) := by
  let a := k*P+r
  let b := succ k*P
  let w := monus b (r+u)
  let E := stepError p c d P K u
  let D := incrementUnits p d P
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hP (positive_product _ _ hd (unit_positive p))
  have span : Γ ⊢[PRAAx] b ≐ k*P+P := by unfold b; ipra_ring
  have top : Γ ⊢[PRAAx] le b (K*P) := mul_le_mul_right P hk
  have inside : Γ ⊢[PRAAx] le (r+u) b :=
    le_trans range (le_congr (.eqRefl _) span.eqSymm (le_add_left _ _))
  have leftTop : Γ ⊢[PRAAx] le (a+u) (K*P) :=
    le_trans (le_congr (by unfold a; ipra_ring) span.eqSymm (add_le_add_left (k*P) range)) top
  have sub := eq_add_of_le inside
  have prior := eq_add_of_le (le_trans (le_add_right r u) inside)
  have rightAt : Γ ⊢[PRAAx] monus b r ≐ w+u := by
    ipra_lc natEq sub-natEq prior
  have rightTop : Γ ⊢[PRAAx] le (w+u) (K*P) :=
    le_trans (le_congr rightAt (.eqRefl _) (GaussianMonicResidualRadius.monus_le_left b r)) top
  have leftAt : Γ ⊢[PRAAx] a+u ≐ k*P+(r+u) := by unfold a; ipra_ring
  have left := distance_congr (first_weight_index p P c d leftAt) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (first_weight_increment p a u P c d K hP hd leftTop)
  have right := distance_congr (.eqRefl _) (first_weight_index p P c d rightAt).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ E D hD (first_weight_increment p w u P c d K hP hd rightTop))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold E stepError; ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hD left (negative_distance _ _ _ _ hD right))

/-- A uniform rate for movement within any part of the fundamental
period, with no restriction that the starting node be the seam. -/
theorem period_increment (p c d P K r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (range : Γ ⊢[PRAAx] le (r+u) P) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (r+u)) (period p c d P K r)
      (incrementError p c d P K u) (incrementUnits p d P) := by
  let D := incrementUnits p d P
  let E := two*stepError p c d P K u
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hP (positive_product _ _ hd (unit_positive p))
  apply qsum_distance_bounded pairedBody pairedBody K (rowData p c d P (r+u)) (rowData p c d P r) E D hD
  ipra_enter [hk] with [hP, hd, range] using [Syn.shift, subst_rowData, E, D, subst_stepError, subst_incrementUnits, subst_unit, PTm.subst_mul]
  let sh (t : PTm n) := Syn.shift t
  let k : PTm (n+1) := var 0
  exact distance_congr (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r+sh u)).eqSymm
    (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm (.eqRefl _) (.eqRefl _)
    (paired_increment (sh p) (sh c) (sh d) (sh P) (sh K) k (sh r) (sh u) hP hd hk range)

theorem period_bound (p c d P K r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] bounded (period p c d P K r) (num 4*(K*K)) one := by
  have cap := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have terms : Γ ⊢[PRAAx] bounded (period p c d P K r) (K*(K*two+K*two)) one := by
    apply uniform_sum_bound _ _ _ _ _ (le_refl one)
    ipra_enter [hk] with [hP, hr, cap] using [Syn.shift, subst_rowData, PTm.subst_mul, PTm.subst_add]
    let sh (u : PTm n) := Syn.shift u
    let k : PTm (n+1) := var 0
    let a := k*sh P+sh r
    let b := monus (succ k*sh P) (sh r)
    have top := mul_le_mul_right (sh P) hk
    have fitA : _ ⊢[PRAAx] le a (sh K*sh P) :=
      le_trans (add_le_add_left (k*sh P) hr) (le_congr (by unfold k sh Syn.shift; ipra_ring) (.eqRefl _) top)
    have fitB := le_trans (GaussianMonicResidualRadius.monus_le_left (succ k*sh P) (sh r)) top
    exact bound_congr (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_difference_same (le_refl one)
        (bounded_product_one (fraction_bound a (sh P) (sh K) hP fitA) (observation_bound (sh p) (sh c*(a*a)) _ cap))
        (bounded_product_one (fraction_bound b (sh P) (sh K) hP fitB) (observation_bound (sh p) (sh c*(b*b)) _ cap)))
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) terms

private def seamBody : PTm 2 :=
  let p := pairVectorField 3 (var 1)
  firstWeight (p 0) (var 0*p 3) (p 3) (p 1) (p 2)

private def seamData (p c d P : PTm n) : PTm n := pairVector 3 ![p,c,d,P]
ipra_subst seamData [pairVector, subst_pairT]

private theorem seam_at (p c d P k : PTm n) :
    Γ ⊢[PRAAx] inst2 seamBody k (seamData p c d P) ≐ firstWeight p (k*P) P c d := by
  let f : PTm 5 := firstWeight (var 1) (var 0*var 4) (var 4) (var 2) (var 3)
  simpa [inst2, seamBody, seamData, f, subst_firstWeight, subst_pairVectorField] using
    subst_pairVector_eq (Γ := Γ) f k ![p,c,d,P]

private theorem paired_zero (p c d P k : PTm n) :
    Γ ⊢[PRAAx] paired p c d P k zero ≐ qsub (firstWeight p (k*P) P c d) (firstWeight p (succ k*P) P c d) :=
  qsub_congr (first_weight_index p P c d (add_zero _)) (first_weight_index p P c d (monus_zero _))

private theorem paired_end (p c d P k : PTm n) :
    Γ ⊢[PRAAx] paired p c d P k P ≐ qsub (firstWeight p (succ k*P) P c d) (firstWeight p (k*P) P c d) := by
  have expand : Γ ⊢[PRAAx] k*P+P ≐ succ k*P := by ipra_ring
  have cap : Γ ⊢[PRAAx] le P (succ k*P) := le_congr (.eqRefl _) expand (le_add_left _ _)
  have split := eq_add_of_le cap
  exact qsub_congr (first_weight_index p P c d expand) (first_weight_index p P c d (by ipra_lc -natEq split-natEq expand))

private theorem period_endpoint (upper : Bool) (p c d P K : PTm n) :
    let x := seamData p c d P
    let S := sum seamBody K x
    let T := sum (shiftBody seamBody) K x
    if upper then Γ ⊢[PRAAx] period p c d P K P ≐ qsub T S
    else Γ ⊢[PRAAx] period p c d P K zero ≐ qsub S T := by
  intro x S T
  cases upper
  · change Γ ⊢[PRAAx] period p c d P K zero ≐ qsub S T
    refine (?_ : Γ ⊢[PRAAx] period p c d P K zero ≐ _).eqTrans
      (qsum_compile_sub (Γ := Γ) seamBody (shiftBody seamBody) K x x (.eqRefl S) (.eqRefl T)).eqSymm
    unfold period
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_live] using [Syn.shift, x, subst_seamData, subst_rowData, subst_pairT]
    ipra_scope k sh Δ
    let y := seamData (sh p) (sh c) (sh d) (sh P)
    have org := (paired_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P) k zero).eqTrans
      (paired_zero (sh p) (sh c) (sh d) (sh P) k)
    exact org.eqTrans (qsum_read_sub seamBody (shiftBody seamBody) k y y
      (seam_at (sh p) (sh c) (sh d) (sh P) k)
      (by simpa only [inst2_shiftBody] using seam_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P) (succ k))).eqSymm
  · change Γ ⊢[PRAAx] period p c d P K P ≐ qsub T S
    refine (?_ : Γ ⊢[PRAAx] period p c d P K P ≐ _).eqTrans
      (qsum_compile_sub (Γ := Γ) (shiftBody seamBody) seamBody K x x (.eqRefl T) (.eqRefl S)).eqSymm
    unfold period
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_live] using [Syn.shift, x, subst_seamData, subst_rowData, subst_pairT]
    ipra_scope k sh Δ
    let y := seamData (sh p) (sh c) (sh d) (sh P)
    have org := (paired_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P) k (sh P)).eqTrans
      (paired_end (sh p) (sh c) (sh d) (sh P) k)
    exact org.eqTrans (qsum_read_sub (shiftBody seamBody) seamBody k y y
      (by simpa only [inst2_shiftBody] using seam_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P) (succ k))
      (seam_at (sh p) (sh c) (sh d) (sh P) k)).eqSymm

/-- The seam mismatch is exactly two copies of the terminal first
moment. All interior sampled coordinates telescope. -/
theorem seam_difference (p c d P K : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qsub (period p c d P K P) (period p c d P K zero) ≐
      qadd (firstWeight p (K*P) P c d) (firstWeight p (K*P) P c d) := by
  let x := seamData p c d P
  let S := sum seamBody K x
  let T := sum (shiftBody seamBody) K x
  have e := (sum_shift_first (Γ := Γ) seamBody K x).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_succ seamBody K x)
  have difference : Γ ⊢[PRAAx] qsub T S ≐ qsub (inst2 seamBody K x) (inst2 seamBody zero x) := by
    ipra_gauss_eq with [e]
  have z := (seam_at (Γ := Γ) p c d P zero).eqTrans
    ((first_weight_index p P c d (zero_mul P)).eqTrans
      ((qmul_congr (GaussianCompactZeroWidth.zero_fraction P hP) (.eqRefl _)).eqTrans (qmul_zero_left _)))
  have read := difference.eqTrans
    ((qsub_congr (seam_at p c d P K) z).eqTrans (qsub_zero_right _ (qmul_canonical _ _)))
  have sign : Γ ⊢[PRAAx] qsub (qsub T S) (qsub S T) ≐ qadd (qsub T S) (qsub T S) := by ipra_gauss_eq
  have a : Γ ⊢[PRAAx] period p c d P K P ≐ qsub T S := period_endpoint true p c d P K
  have b : Γ ⊢[PRAAx] period p c d P K zero ≐ qsub S T := period_endpoint false p c d P K
  exact (qsub_congr a b).eqTrans (sign.eqTrans (qadd_congr read read))

theorem seam_distance (p c d P K A D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (endBound : Γ ⊢[PRAAx] bounded (firstWeight p (K*P) P c d) A D) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K P) (period p c d P K zero) (two*A) D :=
  bound_congr (seam_difference p c d P K hP).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_same hD endBound endBound)

#print axioms period_increment
#print axioms period_bound
#print axioms seam_distance

end LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodizationIncrement
