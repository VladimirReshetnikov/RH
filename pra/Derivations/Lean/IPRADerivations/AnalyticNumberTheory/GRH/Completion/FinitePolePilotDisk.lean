import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotChain
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyDiskCaps

/-!
# The complete disk agreement of one finite continuation step

Notation, in the normalized leftward coordinate `z` about the current center (`z = 1` is the
shift `2w` of the paper, the inner disk `|z| ≤ 1/8` is its radius-`2ρ` disk, `|z| ≤ 4` its
radius-`8w` disk, and `z = 1/2` the next center):

* `F_N` is the Taylor polynomial of degree `d` of a positive finite Laplace quadrature over its
  first `N` nodes (`buffer weight argument d N x`);
* `C` is a reference germ polynomial of the same length.

`disk_agreement_at` proves, for free object variables, the implication

  germ cap `|C| ≤ B` on `|z| ≤ 4`, and `|F_{M+K} - C| ≤ 2^-p` on `|z| ≤ 1/8`
  ⟹ `|F_M - C| ≤ 2^-k` on the disk `|z - 1/2| ≤ 1/8`,

under positivity of the weights and arguments of the first `M+K` nodes, the floor `32 t` for the
arguments of the nodes from `M` on, and the clock

  `Mo = 3(B+1)`, `q = inputPrecision Mo (clock Mo k 8)`, `t = q + binaryLength(4(B+1)) + 1`,
  `2t ≤ d+1`, `4(d+1) ≤ p`, `q+1 ≤ p`.

The steps are those of the paper's finite positive step: the Cauchy table and the positive cap
`2(B+1)` of `F_M` and `F_{M+K}` on the unit disk (existing modules); the tail between the two
cutoffs on `|z| ≤ 1/16` (`FinitePolePilotTail`); and eight shifts of the two-radius estimate
(`FinitePolePilotChain`). No hypothesis is a record or an abbreviation of an unproved statement:
the three formulas `diskCap`, `innerAgreement` and `argumentFloor` are written out below and in
the imported modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianPositiveRealArithmetic (positive positive_sum positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalHorner (canonical evaluate qadd qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation subst_dilated)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right bounded_difference)
open GaussianRationalSyntheticDivision (qmul_congr qone subst_qone)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at shifted_disk_at)
open FinitePolePilotNode (inner)
open FinitePolePilotTail
  (argumentFloor subst_argumentFloor nodeBody nodeData subst_nodeData nodes_positive positive_terms_mono tail_distance)
open PrimeRemainderCauchyPolynomialDifference (difference_length difference_evaluation)
open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle subst_unitCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients defectCircle caps_from_disk_comparisons)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length evaluate_at subst_buffer)
open PrimeRemainderPositiveLaplaceCauchyPayment (shifted_prefix_cap_from_cauchy)
open PrimeRemainderPositiveLaplaceDisk (diskPrefix disk_prefix_cap)
open PrimeRemainderPositiveLaplaceDiskReadback (exact_complex_quadrature)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open PrimeRemainderTwoRadiusChain (clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|F(u/8) - C(u/8)| ≤ 2^-p` for every `u` with `|u| ≤ 1`: agreement of two polynomials on the
inner disk. -/
def innerAgreement (F C p : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift F) (qmul (radiusPoint one (num 8)) (var 0)))
      (evaluate (Syn.shift C) (qmul (radiusPoint one (num 8)) (var 0))) one (unit (Syn.shift p)))
ipra_subst innerAgreement [Syn.shift_subst,Syn.subst_shift]

theorem inner_at (F C p u : PTm n) (h : Γ ⊢[PRAAx] innerAgreement F C p)
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F (qmul (radiusPoint one (num 8)) u))
      (evaluate C (qmul (radiusPoint one (num 8)) u)) one (unit p) := by
  ipra_elim h at u with [hu] using [innerAgreement]

/-! ### The two circle comparisons consumed by the Cauchy table -/

theorem germ_circle (C B : PTm n) (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one) :
    Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one := by
  unfold evaluatedCircle
  ipra_enter [hz] with [germ] using [subst_diskCap,subst_unitCircle,subst_radiusPoint]
  let z : PTm (n+1) := var 0
  have hw : unitCircle z :: Γ.map Fm.shift ⊢[PRAAx] bounded (qmul (radiusPoint (num 4) one) z) (num 4) one :=
    bound_congr (.eqRefl _) (Common.mul_one_right (num 4)) (.eqRefl _)
      (bounded_product_one_right (le_refl one) (radius_bounded (num 4) one (le_refl one))
        (GaussianRationalPowerAlgebra.unit_bounded z hz))
  exact disk_cap_at _ _ _ _ _ _ germ hw

theorem initial_circle (F C p : PTm n) (initial : Γ ⊢[PRAAx] innerAgreement F C p) :
    Γ ⊢[PRAAx] defectCircle F C (radiusPoint one (num 8)) one (unit p) := by
  unfold defectCircle
  ipra_enter [hz] with [initial] using [subst_innerAgreement,subst_unitCircle,subst_radiusPoint,subst_unit]
  exact inner_at _ _ _ (var 0) initial (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz)

/-! ### From a norm bound to a bound for the real part -/

private theorem fraction_real (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] RationalCubeMidpoint.fraction A D ≐ fstT (radiusPoint A D) := by
  let x := RationalCubeMidpoint.fraction A D
  let y := fstT (radiusPoint A D)
  have cx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x := RationalNormalForm.normalize_well_formed _ _ hD
  have cy : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y :=
    (GaussianRationalHorner.ofGaussian_canonical _ _ hD).andE₂.andE₁
  exact RationalFiniteSum.canonical_equal x y (ZT.ofNat A) (ZT.ofNat A) D D cx cy
    (RationalCubeMidpoint.fraction_represents A D hD)
    (GaussianPositiveExponentialOrder.radius_real_representation A D hD) hD hD (by apply ZT.derive; rfl)

theorem real_of_bounded (x A : PTm n) (hc : Γ ⊢[PRAAx] canonical x) (hx : Γ ⊢[PRAAx] positive x)
    (h : Γ ⊢[PRAAx] bounded x A one) : Γ ⊢[PRAAx] rationalLE (fstT x) (fstT (radiusPoint A one)) :=
  rationalLE_congr (.eqRefl _) (fraction_real A one (le_refl one))
    ((GaussianPositiveAxisBound.bounded_iff_scalar_le x A one hc hx (le_refl one)).iffMp h)

/-- The cap of the full window at displacement one, in the node-first form used by the tail
estimate. -/
theorem node_cap (weight argument : PTm 2) (N J x W : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument N J x)) (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum (nodeBody weight argument) N (nodeData J qone x)))
      (fstT (radiusPoint W one)) := by
  have value := exact_complex_quadrature (Γ := Γ) weight argument N J x qone
  have norm := disk_prefix_cap weight argument N J x qone W hw ha GaussianRationalReciprocal.qone_bounded cap
  exact real_of_bounded _ W (sum_canonical _ _ _) (positive_sum _ _ _ (nodes_positive weight argument N J x hw ha))
    (bound_congr value.eqSymm (.eqRefl _) (.eqRefl _) norm)

/-! ### The outer and the inner disk of the difference polynomial in chart coordinates -/

/-- The difference `F_M - C` in the chart coordinate `w = 8z`. -/
def chartPolynomial (weight argument : PTm 2) (M d x C : PTm n) : PTm n :=
  dilated (subCoefficients (buffer weight argument d M x) C (succ d)) d (radiusPoint one (num 8))
ipra_subst chartPolynomial [subst_dilated,subst_subCoefficients,subst_buffer,subst_radiusPoint]

theorem chart_length (weight argument : PTm 2) (M d x C : PTm n) :
    Γ ⊢[PRAAx] length (chartPolynomial weight argument M d x C) ≐ succ d := dilated_length _ _ _

/-- The value of the chart polynomial at `w` is `F_M(w/8) - C(w/8)`. -/
theorem chart_value (weight argument : PTm 2) (M d x C w : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (chartPolynomial weight argument M d x C) w ≐
      GaussianRationalMetric.qsub (evaluate (buffer weight argument d M x) (qmul (radiusPoint one (num 8)) w))
        (evaluate C (qmul (radiusPoint one (num 8)) w)) :=
  (dilation_evaluation _ d _ w (difference_length _ C d)).eqTrans
    (difference_evaluation _ C d _ (buffer_length weight argument d M x) hC)

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

private theorem outer_point (weight argument : PTm 2) (M d x C B w : PTm n)
    (hwM : Γ ⊢[PRAAx] positiveTerms weight M x) (haM : Γ ⊢[PRAAx] positiveTerms argument M x)
    (capM : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M (succ d) x))
      (fstT (radiusPoint (two*(B+one)) one)))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (hw6 : Γ ⊢[PRAAx] bounded w (num 6) one) :
    Γ ⊢[PRAAx] bounded (evaluate (chartPolynomial weight argument M d x C) w) (num 3*(B+one)) one := by
  let W := two*(B+one)
  let pt := qmul (radiusPoint one (num 8)) w
  have hpt : Γ ⊢[PRAAx] bounded pt one one :=
    bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ eight_positive (le_refl one)) (le_refl one)
      (le_of_eq_add (d := two) (by ipra_ring))
      (bounded_product _ _ one (num 8) (num 6) one eight_positive (le_refl one)
        (radius_bounded one (num 8) eight_positive) hw6)
  have fm : Γ ⊢[PRAAx] bounded (evaluate (buffer weight argument d M x) pt) W one :=
    bound_congr (evaluate_at weight argument d M x pt).eqSymm (.eqRefl _) (.eqRefl _)
      (disk_prefix_cap weight argument M (succ d) x pt W hwM haM hpt capM)
  have cc : Γ ⊢[PRAAx] bounded (evaluate C pt) B one :=
    disk_cap_at C (num 4) one B one pt germ
      (bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (le_of_eq_add (d := num 3) (by ipra_ring)) hpt)
  have diff := bounded_difference _ _ W one B one (le_refl one) (le_refl one) fm cc
  have total : Γ ⊢[PRAAx] bounded (GaussianRationalMetric.qsub (evaluate (buffer weight argument d M x) pt)
      (evaluate C pt)) (num 3*(B+one)) one :=
    bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (le_refl one) (le_refl one))
      (le_refl one) (le_of_eq_add (d := one) (by dsimp only [W]; ipra_ring)) diff
  exact bound_congr (chart_value weight argument M d x C w hC).eqSymm (.eqRefl _) (.eqRefl _) total

/-- `|F_M - C| ≤ 3(B+1)` on the unit disk of `z`, that is on `|w| ≤ 6` (in fact `|w| ≤ 8`). -/
theorem outer_formula (weight argument : PTm 2) (M d x C B : PTm n)
    (hwM : Γ ⊢[PRAAx] positiveTerms weight M x) (haM : Γ ⊢[PRAAx] positiveTerms argument M x)
    (capM : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M (succ d) x))
      (fstT (radiusPoint (two*(B+one)) one)))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one) :
    Γ ⊢[PRAAx] diskCap (chartPolynomial weight argument M d x C) (num 6) one (num 3*(B+one)) one := by
  unfold diskCap
  ipra_enter [hw6] with [hwM,haM,capM,hC,germ] using [subst_positiveTerms,subst_diskCap,subst_length,
    subst_chartPolynomial,shiftedPrefix,subst_sum,subst_pairT,subst_radiusPoint]
  exact outer_point weight argument _ _ _ _ _ (var 0) hwM haM capM hC germ hw6

private theorem inner_point (weight argument : PTm 2) (M K d x C B p q t w : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument M K x (num 32*t))
    (hdeg : Γ ⊢[PRAAx] le (two*t) (succ d))
    (capNode : Γ ⊢[PRAAx] rationalLE (fstT (sum (nodeBody weight argument) (M+K) (nodeData (succ d) qone x)))
      (fstT (radiusPoint (two*(B+one)) one)))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (pay : Γ ⊢[PRAAx] le (two*(two*(B+one))*unit (succ q)) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ q) p) (hw2 : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded (evaluate (chartPolynomial weight argument M d x C) w) one (unit q) := by
  let W := two*(B+one)
  let FN := buffer weight argument d (M+K) x
  let FM := buffer weight argument d M x
  let u := qmul (radiusPoint two one) w
  let pt := qmul (radiusPoint one (num 8)) w
  have h16 : Γ ⊢[PRAAx] le one (num 16) := le_of_eq_add (d := num 15) (by ipra_ring)
  have hu : Γ ⊢[PRAAx] bounded u one one :=
    bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (le_refl one) Common.one_le_two)
      (le_refl one) (le_of_eq_add (d := zero) (by ipra_ring))
      (bounded_product _ _ two one one two (le_refl one) Common.one_le_two
        (radius_bounded two one (le_refl one)) hw2)
  have scale : Γ ⊢[PRAAx] qmul inner (radiusPoint two one) ≐ radiusPoint one (num 8) :=
    (radius_multiply one (num 16) two one h16 (le_refl one)).eqTrans
      ((radius_congr (.eqRefl _) (by ipra_ring)).eqTrans (radius_rescale one (num 8) two eight_positive Common.one_le_two))
  have point : Γ ⊢[PRAAx] qmul inner u ≐ pt :=
    (qmul_associative inner (radiusPoint two one) w).eqSymm.eqTrans (qmul_congr scale (.eqRefl w))
  have tail := tail_distance weight argument M K d x u W t hw ha hu floor hdeg capNode
  have tail' : Γ ⊢[PRAAx] distanceBounded (evaluate FM pt) (evaluate FN pt) (two*W) (unit t) :=
    distance_symmetric _ _ _ _ (unit_positive t)
      (distance_congr (evaluate_congr (.eqRefl FN) point) (evaluate_congr (.eqRefl FM) point) (.eqRefl _) (.eqRefl _) tail)
  have tailQ : Γ ⊢[PRAAx] distanceBounded (evaluate FM pt) (evaluate FN pt) one (unit (succ q)) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive t) (unit_positive (succ q))
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay) tail'
  have hw1 : Γ ⊢[PRAAx] bounded w one one :=
    bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one) (le_of_eq_add (d := one) (by ipra_ring)) hw2
  have initQ : Γ ⊢[PRAAx] distanceBounded (evaluate FN pt) (evaluate C pt) one (unit (succ q)) :=
    bounded_radius_mono_den (unit_positive (succ q)) (pw_le_pw_exp Common.one_le_two hprec)
      (inner_at FN C p w initial hw1)
  have both := distance_triangle_same _ _ _ one one (unit (succ q)) (unit_positive (succ q)) tailQ initQ
  have payq : Γ ⊢[PRAAx] le ((one+one)*unit q) (one*unit (succ q)) :=
    le_congr (by ipra_ring) ((one_mul _).eqTrans ((pw_succ two q).eqTrans (mul_comm _ _))).eqSymm
      (le_refl (two*unit q))
  have fin : Γ ⊢[PRAAx] distanceBounded (evaluate FM pt) (evaluate C pt) one (unit q) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive (succ q)) (unit_positive q) payq both
  exact bound_congr (chart_value weight argument M d x C w hC).eqSymm (.eqRefl _) (.eqRefl _) fin

/-- `|F_M - C| ≤ 2^-q` on `|z| ≤ 1/16`, that is on `|w| ≤ 1/2`: the tail between the cutoffs is
paid by `2(2(B+1)) 2^(q+1) ≤ 2^t`, the initial agreement by `q+1 ≤ p`. -/
theorem inner_formula (weight argument : PTm 2) (M K d x C B p q t : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument M K x (num 32*t))
    (hdeg : Γ ⊢[PRAAx] le (two*t) (succ d))
    (capNode : Γ ⊢[PRAAx] rationalLE (fstT (sum (nodeBody weight argument) (M+K) (nodeData (succ d) qone x)))
      (fstT (radiusPoint (two*(B+one)) one)))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (pay : Γ ⊢[PRAAx] le (two*(two*(B+one))*unit (succ q)) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ q) p) :
    Γ ⊢[PRAAx] diskCap (chartPolynomial weight argument M d x C) one two one (unit q) := by
  unfold diskCap
  ipra_enter [hw2] with [hw,ha,floor,hdeg,capNode,hC,initial,pay,hprec] using [subst_positiveTerms,
    subst_argumentFloor,subst_innerAgreement,subst_length,subst_chartPolynomial,subst_buffer,subst_sum,
    subst_nodeData,subst_qone,subst_radiusPoint,subst_unit]
  exact inner_point weight argument _ _ _ _ _ _ _ _ _ (var 0) hw ha floor hdeg capNode hC initial pay hprec hw2

/-! ### The disk agreement -/

/-- One finite continuation step with complete disk agreement. From the germ cap `B` on the
disk of radius four and the agreement `2^-p` of the long window with the germ on the inner disk
about the current center, the short window agrees with the germ within `2^-k` on the inner disk
about the next center `z = 1/2`: for every `v` with `|v| ≤ 1`,
`|F_M((4+v)/8) - C((4+v)/8)| ≤ 2^-k`. -/
theorem disk_agreement_at (weight argument : PTm 2) (M K d x C B p k v : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    let Mo := num 3*(B+one)
    let q := inputPrecision Mo (clock Mo k (num 8))
    let t := q+binaryLength (two*(two*(B+one)))+one
    (Γ ⊢[PRAAx] argumentFloor argument M K x (num 32*t)) →
    (Γ ⊢[PRAAx] le (two*t) (succ d)) →
    (Γ ⊢[PRAAx] le (num 4*succ d) p) →
    (Γ ⊢[PRAAx] le (succ q) p) →
    (Γ ⊢[PRAAx] distanceBounded
      (evaluate (buffer weight argument d M x) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      (evaluate C (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k)) := by
  intro Mo q t floor hdeg hpay hprec
  let N := M+K
  let J := succ d
  let W := two*(B+one)
  let L := binaryLength (two*W)
  have hMN : Γ ⊢[PRAAx] le M N := le_add_right M K
  have caps := caps_from_disk_comparisons weight argument N J x C d B p (le_refl J) hC hcan hw ha
    (germ_circle C B germ) (initial_circle _ C p initial)
  have capM := shifted_prefix_cap_from_cauchy weight argument M N J x B p hMN hw ha hpay caps
  have capN := shifted_prefix_cap_from_cauchy weight argument N N J x B p (le_refl N) hw ha hpay caps
  have hwM := positive_terms_mono weight M N x hMN hw
  have haM := positive_terms_mono argument M N x hMN ha
  have capNode := node_cap weight argument N J x W hw ha capN
  have pay : Γ ⊢[PRAAx] le (two*W*unit (succ q)) (unit t) := by
    have length : Γ ⊢[PRAAx] le (two*W) (unit L) := (binary_length_correct (two*W)).andE₁
    have exponent : Γ ⊢[PRAAx] unit L*unit (succ q) ≐ unit t :=
      (pw_add two L (succ q)).eqSymm.eqTrans (congrAp2 powF (by dsimp only [t,L,W]; ipra_ring) (.eqRefl two))
    exact le_congr (.eqRefl _) exponent (mul_le_mul_right (unit (succ q)) length)
  have outer := outer_formula weight argument M d x C B hwM haM capM hC germ
  have inner := inner_formula weight argument M K d x C B p q t hw ha floor hdeg capNode hC initial pay hprec
  have final := shifted_disk_at (chartPolynomial weight argument M d x C) d Mo k v
    (chart_length weight argument M d x C) outer inner hv
  exact bound_congr (chart_value weight argument M d x C _ hC) (.eqRefl _) (.eqRefl _) final

#print axioms disk_agreement_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotDisk
