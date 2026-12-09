import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpLog

/-!
# The named logarithms of `N/b` and `b/N` are opposite, sample by sample

`GaussianPositiveRationalLogarithm.sample p a b` is the sample at the clock `p` of the named
logarithm of `a/b`: the sum of the mesh logarithm of `a` and the negated mesh logarithm of `b`, both
read at the clock `k = p + normalizer 2`. Write `λ_P = sample P N b` and `λ'_e = sample e b N`.

Proved here, as object derivations for free terms:

* `neg_sum`, `swap_neg`, `neg_mul`: the Gaussian identities `0 - (x + y) = (0 - y) + (0 - x)`,
  `b - (0 - m) = m - (0 - b)` and `(-r) x = (0 - x) r` (checked on raw representations);
* `two_clock_mono`: `(a' + b')/(a' b') ≤ (a + b)/(a b)` for `a ≤ a'`, `b ≤ b'` (cross-multiplied);
* `log_antisymmetry`: for `N, b ≥ 1` and any clocks `P`, `e`,

    `|λ_P - (0 - λ'_e)| ≤ 7 (2^-P + 2^-e)`.

  The negated mesh logarithm is within `5/2^k` of minus the mesh logarithm at the same clock
  (`GaussianMeshLogSign.original_log_negation` and `GaussianNameRingLaws.negative_sample_error`), and
  the mesh logarithm is regular (`GaussianGammaFiniteApproximantName.log_regular`), which moves the
  remaining samples between the two clocks.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogAntisymmetry

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero qadd qmul canonical represents qadd_represents qmul_represents qadd_canonical
  qmul_canonical canonical_unique represents_congr positive_product zero_represents)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical qsub_represents
  qnegative_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to qadd_congr qsub_congr qmul_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_neg im_neg re_zero im_zero)
open GaussianExponentialReference (add_sample unit_monotone)
open GaussianPositiveRationalLogarithm (baseF negativeF sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Three Gaussian identities -/

/-- `0 - (x + y) = (0 - y) + (0 - x)`. -/
theorem neg_sum (x y : PTm n) : Γ ⊢[PRAAx] qsub qzero (qadd x y) ≐ qadd (qsub qzero y) (qsub qzero x) := by
  have hD := positive_product _ _ (raw_den_positive (Γ := Γ) x) (raw_den_positive y)
  have rx := rescale_to x _ _ (rawDen y) (rawDen x*rawDen y) (raw_represents (Γ := Γ) x) (.eqRefl _)
  have ry := rescale_to y _ _ (rawDen x) (rawDen x*rawDen y) (raw_represents (Γ := Γ) y) (mul_comm _ _)
  have z := zero_represents (Γ := Γ) (rawDen x*rawDen y)
  have lhs := qsub_represents _ _ _ _ _ hD z (qadd_represents _ _ _ _ _ hD rx ry)
  have rhs := qadd_represents _ _ _ _ _ hD (qsub_represents _ _ _ _ _ hD z ry) (qsub_represents _ _ _ _ _ hD z rx)
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_sub, im_sub, re_zero, im_zero, GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.im_scale] <;> ring

/-- `b - (0 - m) = m - (0 - b)`. -/
theorem swap_neg (b m : PTm n) : Γ ⊢[PRAAx] qsub b (qsub qzero m) ≐ qsub m (qsub qzero b) := by
  have hD := positive_product _ _ (raw_den_positive (Γ := Γ) b) (raw_den_positive m)
  have rb := rescale_to b _ _ (rawDen m) (rawDen b*rawDen m) (raw_represents (Γ := Γ) b) (.eqRefl _)
  have rm := rescale_to m _ _ (rawDen b) (rawDen b*rawDen m) (raw_represents (Γ := Γ) m) (mul_comm _ _)
  have z := zero_represents (Γ := Γ) (rawDen b*rawDen m)
  have lhs := qsub_represents _ _ _ _ _ hD rb (qsub_represents _ _ _ _ _ hD z rm)
  have rhs := qsub_represents _ _ _ _ _ hD rm (qsub_represents _ _ _ _ _ hD z rb)
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qsub_canonical _ _) hD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_sub, im_sub, re_zero, im_zero, GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.im_scale] <;> ring

/-- `(-r) x = (0 - x) r`. -/
theorem neg_mul (r x : PTm n) : Γ ⊢[PRAAx] qmul (qnegative r) x ≐ qmul (qsub qzero x) r := by
  have hr := raw_den_positive (Γ := Γ) r
  have hx := raw_den_positive (Γ := Γ) x
  have hD := positive_product _ _ hr hx
  have lhs := qmul_represents _ _ _ _ _ _ hr hx (qnegative_represents _ _ _ (raw_represents (Γ := Γ) r)) (raw_represents (Γ := Γ) x)
  have rhs := qmul_represents _ _ _ _ _ _ hx hr
    (qsub_represents _ _ _ _ _ hx (zero_represents (rawDen x)) (raw_represents (Γ := Γ) x)) (raw_represents (Γ := Γ) r)
  apply canonical_unique _ _ _ _ (qmul_canonical _ _) (qmul_canonical _ _) hD lhs
  apply represents_congr (.eqRefl _) ?_ (mul_comm _ _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_neg, im_neg, re_zero, im_zero] <;> ring

/-- `(a' + b')/(a' b') ≤ (a + b)/(a b)` for `a ≤ a'` and `b ≤ b'`, cross-multiplied, with a factor `C`. -/
theorem two_clock_mono (a b a' b' C : PTm n) (ha : Γ ⊢[PRAAx] le a a') (hb : Γ ⊢[PRAAx] le b b') :
    Γ ⊢[PRAAx] le ((C*(a'+b'))*(a*b)) ((C*(a+b))*(a'*b')) := by
  ipra_le 𝔞 C*(𝔞 (a*a')*sl hb+𝔞 (b*b')*sl ha)

/-! ### Antisymmetry of the sampled logarithm -/

/-- The negated mesh logarithm at the clock `k` is within `5/2^k` of minus the mesh logarithm. -/
theorem negative_close (N k : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 negativeF k (GaussianGammaEulerShift.negativeLogData N))
      (qsub qzero (ap2 baseF k N)) (two+GaussianNameRingLaws.three) (unit k) := by
  have c1 := GaussianNameEquivalence.cross_diagonal_at k (GaussianMeshLogSign.original_log_negation N hN)
  have c2 := GaussianNameRingLaws.negative_sample_error GaussianGammaFiniteApproximantName.logF N k
    (GaussianGammaFiniteApproximantName.log_regular N hN)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive k) c1 c2

/-- `|λ_P - (0 - λ'_e)| ≤ 7 (2^-P + 2^-e)` for the samples `λ_P` of the named logarithm of `N/b`
and `λ'_e` of the named logarithm of `b/N`. -/
theorem log_antisymmetry (N b P e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (sample P N b) (qsub qzero (sample e b N))
      (num 7*(unit P+unit e)) (unit P*unit e) := by
  let kP := GaussianFastValueCut.exponent two P
  let ke := GaussianFastValueCut.exponent two e
  let x1 := ap2 baseF kP N
  let y1 := ap2 negativeF kP (GaussianGammaEulerShift.negativeLogData b)
  let x2 := ap2 baseF ke b
  let y2 := ap2 negativeF ke (GaussianGammaEulerShift.negativeLogData N)
  let nP := ap2 baseF ke N
  let bP := ap2 baseF kP b
  have hkP := unit_positive (Γ := Γ) kP
  have hke := unit_positive (Γ := Γ) ke
  have hK : Γ ⊢[PRAAx] le one (unit kP*unit ke) := positive_product _ _ hkP hke
  have eL : Γ ⊢[PRAAx] sample P N b ≐ qadd x1 y1 :=
    add_sample baseF negativeF N (GaussianGammaEulerShift.negativeLogData b) P
  have eL' : Γ ⊢[PRAAx] sample e b N ≐ qadd x2 y2 :=
    add_sample baseF negativeF b (GaussianGammaEulerShift.negativeLogData N) e
  have rN := GaussianGammaFiniteApproximantName.log_regular N hN
  have rb := GaussianGammaFiniteApproximantName.log_regular b hb
  -- `x1 ≈ 0 - y2`
  have pN : Γ ⊢[PRAAx] distanceBounded x1 nP (unit kP+unit ke) (unit kP*unit ke) :=
    GaussianNameEquivalence.point_at _ N kP ke rN
  have nN := negative_close N ke hN
  have nN' : Γ ⊢[PRAAx] distanceBounded nP (qsub qzero y2) (num 5*unit kP) (unit kP*unit ke) := by
    have s := bound_congr (swap_neg nP y2).eqSymm (.eqRefl _) (.eqRefl _) nN
    exact distance_radius_mono _ _ _ _ _ _ hke hK (by unfold GaussianNameRingLaws.three; ipra_le 0) s
  have d1 := distance_triangle_same _ _ _ _ _ _ hK pN nN'
  -- `y1 ≈ 0 - x2`
  have nb := negative_close b kP hb
  have nb' : Γ ⊢[PRAAx] distanceBounded y1 (qsub qzero bP) (num 5*unit ke) (unit kP*unit ke) :=
    distance_radius_mono _ _ _ _ _ _ hkP hK (by unfold GaussianNameRingLaws.three; ipra_le 0) nb
  have pb : Γ ⊢[PRAAx] distanceBounded bP x2 (unit kP+unit ke) (unit kP*unit ke) :=
    GaussianNameEquivalence.point_at _ b kP ke rb
  have pb' := GaussianFastValueCut.distance_difference_same qzero bP qzero x2 zero _ _ hK
    (GaussianRationalPowerDifference.distance_refl_zero qzero _ hK) pb
  have d2 := distance_triangle_same _ _ _ _ _ _ hK nb' pb'
  have both := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hK d1 d2
  have target : Γ ⊢[PRAAx] qsub qzero (sample e b N) ≐ qadd (qsub qzero y2) (qsub qzero x2) :=
    (qsub_congr (.eqRefl _) eL').eqTrans (neg_sum x2 y2)
  have joined := distance_congr eL.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _) both
  have hP : Γ ⊢[PRAAx] le (unit P) (unit kP) := unit_monotone (le_add_right _ _)
  have he : Γ ⊢[PRAAx] le (unit e) (unit ke) := unit_monotone (le_add_right _ _)
  refine distance_radius_mono _ _ _ _ _ _ hK (positive_product _ _ (unit_positive P) (unit_positive e)) ?_ joined
  exact le_trans (le_of_eq_add (d := zero) (by ipra_ring))
    (two_clock_mono (unit P) (unit e) (unit kP) (unit ke) (num 7) hP he)

#print axioms log_antisymmetry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogAntisymmetry
