import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelRows

/-! The literal parity-one theta sum at the ordinary twist prime has
a uniform bound from exact finite Abel summation at small time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelTheta

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAbelVariation (prefixRadius)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianPositiveRadiusFiniteSum (boundBy enlarge_radius)
open GaussianRationalAbel (productBody product_at)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left bounded_negative qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianEmbedding (embed scalarZero scalar_zero_represents)
open RationalValueBounds (upper_congr upper_of_radius)
open TwistThetaAbelLinearMass (linearBody linear_at radius_natural)
open TwistThetaCandidateReadback (primeThetaBody prime_body_at primeCharacter)
open TwistThetaEvenGaussianMass (evenBody evenData even_at evenValue even_mass odd_weight_at)
open TwistThetaOrdinaryAbelRows (cBody fBody data subst_data c_at f_at f_sum c_prefixes f_canonical f_sorted)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOriginalCoefficients (originalData original_body_at original_weight_bound subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPrimePrefixRadius (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem even_unit (P U V p z i : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] bounded (inst2 fBody i (data P U V p z)) one one := by
  have amp : Γ ⊢[PRAAx] bounded (inst2 plainBody i zero) one one := by rw [plain_at]; exact qone_bounded
  ipra_rcases (original_weight_bound plainBody i U V zero p zero z hV (zero_le one) amp) as ⟨hD, cap, inv, observed⟩
  have read := even_at (Γ := Γ) i U V p z
  exact bound_congr (read.eqTrans (f_at P U V p z i).eqSymm) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm cap) observed)

private theorem variation_mass (N P U V p z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le U V) :
    let x := data P U V p z
    Γ ⊢[PRAAx] bounded (qadd (sum fBody N x) (qadd (sum (shiftBody fBody) N x) (inst2 fBody N x)))
      (num 8*V) U := by
  intro x
  let F := inst2 fBody zero x
  let s := sum (shiftBody fBody) N x
  let L := sum fBody (succ N) x
  have unitToTime : Γ ⊢[PRAAx] le (one*U) (V*one) :=
    le_congr (one_mul U).eqSymm (Common.mul_one_right V).eqSymm below
  have first : Γ ⊢[PRAAx] bounded F V U :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hU unitToTime (even_unit P U V p z zero hV)
  have last : Γ ⊢[PRAAx] bounded (inst2 fBody N x) V U :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hU unitToTime (even_unit P U V p z N hV)
  have tailBound : Γ ⊢[PRAAx] bounded L (num 3*V) U :=
    bound_congr (f_sum (succ N) P U V p z).eqSymm (.eqRefl _) (.eqRefl _)
      (even_mass (succ N) U V p z (Common.one_le_succ N) hU hV)
  have read := (qsub_congr (sum_shift_first (Γ := Γ) fBody N x) (.eqRefl F)).eqTrans
    (qadd_sub_cancel F s (sum_canonical _ _ _))
  have shifted := bound_congr read (.eqRefl _) (.eqRefl _)
    (bounded_sum_same L (GaussianRationalMetric.qnegative F) (num 3*V) V U hU
      tailBound (bounded_negative F V U hU first))
  have regular := bound_congr (f_sum N P U V p z).eqSymm (.eqRefl _) (.eqRefl _) (even_mass N U V p z hN hU hV)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ U hU regular (bounded_sum_same _ _ _ _ U hU shifted last))

private theorem bound_from_positive_radius (q r A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] boundBy q r) (cap : Γ ⊢[PRAAx] bounded r A D) :
    Γ ⊢[PRAAx] bounded q A D := by
  have near := (GaussianReconstructionRoots.distance_zero_iff r A D hD).iffMpr cap
  have ordered := upper_congr (.eqRefl _) RationalGaussianRealPart.real_zero (.eqRefl _) (.eqRefl _)
    (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ A D hD near))
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul D)
    (enlarge_radius q r scalarZero zero one A D h (le_refl one) hD (scalar_zero_represents one) ordered)

private theorem ordinary_abel_read (N P U V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    let g := productBody cBody (linearBody fBody)
    let x := data P U V p z
    Γ ⊢[PRAAx] thetaSum plainBody N P U V one p zero z ≐
      qmul (radiusPoint U V) (sum g N x) := by
  intro g x
  let t := radiusPoint U V
  unfold thetaSum
  refine Prf.eqTrans ?_ (sum_multiply g t N x)
  ipra_qsum_congr with [hV] using [x, t, subst_data, GaussianDominantPairAlgebra.subst_radiusPoint, subst_originalData]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  let y := data (sh P) (sh U) (sh V) (sh p) (sh z)
  let S := radiusPoint (sh U) (sh V)
  let v := evenValue (succ i*sh U) (sh V) (sh p) (sh z)
  let χ := primeCharacter (sh P) (succ i)
  let a := originalData (sh U) (sh V) one (sh p) zero (sh z)
  have left := (prime_body_at (Γ := Δ) evenBody (sh P) a i).eqTrans
    (qmul_congr (odd_weight_at i (sh U) (sh V) (sh p) (sh z) hV) (.eqRefl χ))
  have swap : Δ ⊢[PRAAx] qmul (inst2 cBody i y) (natScale (succ i) (inst2 fBody i y)) ≐
      qmul χ (natScale (succ i) v) :=
    qmul_congr (c_at (sh P) (sh U) (sh V) (sh p) (sh z) i)
      (GaussianRationalNaturalScale.natScale_congr (.eqRefl (succ i)) (f_at (sh P) (sh U) (sh V) (sh p) (sh z) i))
  have scale : Δ ⊢[PRAAx] qmul S (natScale (succ i) v) ≐ qmul (radiusPoint (succ i*sh U) (sh V)) v := by
    have factor := (qmul_congr (.eqRefl S) (radius_natural (succ i))).eqTrans
      ((radius_multiply (sh U) (sh V) (succ i) one hV (le_refl one)).eqTrans
        (radius_congr (mul_comm _ _) (Common.mul_one_right _)))
    exact (qmul_congr (.eqRefl S) (natScale_as_product (succ i) v)).eqTrans
      ((qmul_associative S (naturalPoint (succ i)) v).eqSymm.eqTrans (qmul_congr factor (.eqRefl v)))
  have rearrange : Δ ⊢[PRAAx] qmul S (qmul χ (natScale (succ i) v)) ≐
      qmul (qmul (radiusPoint (succ i*sh U) (sh V)) v) χ :=
    (qmul_associative S χ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S χ) (.eqRefl _)).eqTrans
        ((qmul_associative χ S _).eqTrans ((qmul_congr (.eqRefl χ) scale).eqTrans (qmul_commutative χ _))))
  change Δ ⊢[PRAAx] inst2 (primeThetaBody evenBody) i (pairT (sh P) a) ≐ qmul S (inst2 g i y)
  rw [show g = productBody cBody (linearBody fBody) from rfl, product_at, linear_at]
  exact left.eqTrans ((qmul_congr (.eqRefl S) swap).eqTrans rearrange).eqSymm

private theorem embedded_bound (R : PTm n) :
    Γ ⊢[PRAAx] bounded (embed (fraction R one)) R one :=
  bound_congr (((GaussianStirlingOddCoefficients.fraction_embed R one (le_refl one)).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point R one (le_refl one))).eqSymm)
    (.eqRefl _) (.eqRefl _) (radius_bounded R one (le_refl one))

/-- For the even Gaussian the first observation bounds all variation. -/
theorem descending_bound (c : PTm 2) (N P U V p z R : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (late : Γ ⊢[PRAAx] le N (unit p))
    (prefixes : Γ ⊢[PRAAx] prefixRadius c N (data P U V p z) R one) :
    Γ ⊢[PRAAx] bounded (sum (productBody c fBody) N (data P U V p z)) R one := by
  have first := GaussianRationalHorner.canonical_congr (f_at (Γ := Γ) P U V p z zero) (qmul_canonical _ _)
  have raw := TwistThetaAbelLinearBound.descending_abel_bound c fBody N (data P U V p z) R one
    hN (le_refl _) prefixes first (f_sorted N P U V p z hV late)
  have scaled := bounded_product_one_left (le_refl one) (embedded_bound R) (even_unit P U V p z zero hV)
  exact bound_from_positive_radius _ _ _ _ (le_refl _) raw
    (bound_congr (.eqRefl _) (Common.mul_one_right R) (.eqRefl _) scaled)

/-- At odd parity the input coordinate contributes a factor U/V
which cancels the inverse-time mass of the even weights. -/
theorem linear_bound (c : PTm 2) (N P U V p z R : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le U V) (late : Γ ⊢[PRAAx] le N (unit p))
    (prefixes : Γ ⊢[PRAAx] prefixRadius c N (data P U V p z) R one) :
    Γ ⊢[PRAAx] bounded
      (qmul (radiusPoint U V) (sum (productBody c (linearBody fBody)) N (data P U V p z))) (num 8*R) one := by
  let x := data P U V p z
  let S := qadd (sum fBody N x) (qadd (sum (shiftBody fBody) N x) (inst2 fBody N x))
  let r := embed (fraction R one)
  have raw := TwistThetaAbelLinearBound.weighted_abel_bound c fBody N x R one hN (le_refl one)
    prefixes (f_canonical N P U V p z) (f_sorted N P U V p z hV late)
  have rBound := embedded_bound (Γ := Γ) R
  have mass := variation_mass N P U V p z hN hU hV below
  have major : Γ ⊢[PRAAx] bounded (qmul r S) (R*(num 8*V)) U := bounded_product_one_left hU rBound mass
  have abel := bound_from_positive_radius _ _ _ _ hU raw major
  have timed := bounded_product _ _ _ _ _ _ hV hU (radius_bounded U V hV) abel
  have hVU : Γ ⊢[PRAAx] le one (V*U) := by ipra_pos with [hV, hU]
  exact bounded_radius_mono _ _ _ _ _ hVU (le_refl one) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) timed

#print axioms descending_bound
#print axioms linear_bound

/-- The true finite odd Gaussian theta sum at the ordinary twist prime
has uniform norm at most eight times the character-prefix radius. -/
theorem odd_theta_abel_bound (N P U V p z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le U V) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (late : Γ ⊢[PRAAx] le N (unit p)) :
    Γ ⊢[PRAAx] bounded (thetaSum plainBody N P U V one p zero z) (num 8*radius P) one := by
  exact bound_congr (ordinary_abel_read N P U V p z hV).eqSymm (.eqRefl _) (.eqRefl _)
    (linear_bound cBody N P U V p z (radius P) hN hU hV below late (c_prefixes N P U V p z hp odd))

#print axioms odd_theta_abel_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelTheta
