import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNamedGaussianBilateral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes

/-! The literal first moment on the conductor grid observes the
original ordinary quadratic theta coefficients at physical time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialNamed

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayMesh (observation subst_observation)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierFrequencyCancellation (weight_cancel)
open GaussianFourierMomentCommonGrid (weight)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul positive_product ofGaussian_canonical qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (power_one qmul_commutative qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open QSumTactics (qsum_distance_bounded qsum_distance_add_same)
open TwistThetaCandidateReadback (primeThetaBody prime_body_at primeThetaTerm primeCharacter)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianCoefficientComparison (spatial_coefficient)
open TwistThetaGaussianUniformCoefficientBudget (spatialError coefficient_units_positive spatial_error_monotone)
open TwistThetaNamedGaussianBilateral (subst_numerator subst_denominator subst_spatialError subst_coefficientUnits)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOrdinaryOddSpatialFold
  (weightedEntry weightedBody weighted_at params subst_params shifted_prefix positivePrefix residueSum residue_sum_as_positive_pair)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData original_body_at originalTerm)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaOriginalTruncation (thetaSum character_unit)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The frozen parameter is π times the square of the conductor-scaled
time. The cofinal chart can retain the square numerator and denominator. -/
def numeratorSquare (h P U : PTm n) : PTm n := numerator h (P*U)*numerator h (P*U)
def denominatorSquare (h V : PTm n) : PTm n := denominator h V*denominator h V
ipra_subst numeratorSquare [subst_numerator]
ipra_subst denominatorSquare [subst_denominator]

theorem physical_coordinate (P i U V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qmul (fraction (P*U) V) (fraction i P) ≐ radiusPoint (i*U) V := by
  have hVP := positive_product (Γ := Γ) V P hV hP
  have factor := qmul_congr (fraction_is_radius_point (P*U) V hV) (fraction_is_radius_point i P hP)
  have eq := (fraction_congr ((P*U)*i) (P*(i*U)) (V*P) (P*V) (by ipra_ring) (mul_comm V P)).eqTrans
    (fraction_cancel P (i*U) V hP hV)
  exact factor.eqTrans ((radius_multiply (P*U) V i P hV hP).eqTrans
    ((fraction_is_radius_point ((P*U)*i) (V*P) hVP).eqSymm.eqTrans
      (eq.eqTrans (fraction_is_radius_point (i*U) V hV))))

theorem physical_gaussian (p h P i U V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) :
    let a := numerator h (i*U)
    let b := denominator h V
    Γ ⊢[PRAAx] weight p i P (numeratorSquare h P U) (denominatorSquare h V) ≐ observation (a*a) (b*b) p := by
  intro a b
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := GaussianCoefficientNameBounds.unit_positive _
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hβ hV
  have read : Γ ⊢[PRAAx] weight p i P (numeratorSquare h P U) (denominatorSquare h V) ≐
      weight p (a*P) (b*P) one one := by
    change Γ ⊢[PRAAx] observation (numeratorSquare h P U*(i*i)) (denominatorSquare h V*(P*P)) p ≐
      observation (one*((a*P)*(a*P))) (one*((b*P)*(b*P))) p
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
      with [by unfold numeratorSquare a numerator; ipra_ring, by unfold denominatorSquare b; ipra_ring, .eqRefl p]
      using [subst_observation]
  have target : Γ ⊢[PRAAx] weight p a b one one ≐ observation (a*a) (b*b) p := by
    change Γ ⊢[PRAAx] observation (one*(a*a)) (one*(b*b)) p ≐ _
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3) with [one_mul _, one_mul _, .eqRefl p] using [subst_observation]
  exact read.eqTrans ((weight_cancel p a b one one P hb (le_refl one) hP).eqTrans target)

private theorem named_row (p P i U V x : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    let X := originalData U V one p zero x
    let A := succ i*U
    let s := radiusPoint A V
    let v := ap2 weightF p (weightData A V x)
    Γ ⊢[PRAAx] inst2 (primeThetaBody (originalBody plainBody)) i (pairT P X) ≐
      qmul (primeCharacter P (succ i)) (qmul s v) := by
  intro X A s v
  have hs : Γ ⊢[PRAAx] GaussianRationalHorner.canonical s := ofGaussian_canonical _ _ hV
  have inner : Γ ⊢[PRAAx] originalTerm plainBody i U V one p zero x ≐ qmul s v := by
    have e := qmul_congr (Γ := Γ) (power_one s hs) (.eqRefl v)
    have f := (qmul_commutative (Γ := Γ) GaussianRationalSyntheticDivision.qone (qmul s v)).eqTrans (qmul_one_right _ (qmul_canonical _ _))
    simpa only [originalTerm, A, s, v, plain_at, GaussianRationalReciprocal.qone, GaussianRationalSyntheticDivision.qone] using (qmul_congr (.eqRefl GaussianRationalSyntheticDivision.qone) e).eqTrans f
  have read := (original_body_at (Γ := Γ) plainBody i U V one p zero x).eqTrans inner
  exact (prime_body_at (originalBody plainBody) P X i).eqTrans
    ((qmul_congr read (.eqRefl _)).eqTrans (qmul_commutative _ _))

theorem spatial_row (p h q P i U V N T x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (width : Γ ⊢[PRAAx] le U (T*V)) (live : Γ ⊢[PRAAx] lt i N) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (fraction (P*U) V) (weightedEntry p c d P (succ i)))
      (inst2 (primeThetaBody (originalBody plainBody)) i (pairT P (originalData U V one p zero x)))
      ((N*T)*spatialError p h q (U*N) x) (coefficientUnits p h q) := by
  intro c d
  let j := succ i
  let A := j*U
  let w := fraction (P*U) V
  let u := fraction j P
  let s := radiusPoint A V
  let g := weight p j P c d
  let C := primeCharacter P j
  have hD := coefficient_units_positive (Γ := Γ) p h q
  have index : Γ ⊢[PRAAx] le A (U*N) := le_congr (mul_comm U j) (.eqRefl _) (mul_le_mul_left U live)
  have cap : Γ ⊢[PRAAx] le A ((N*T)*V) :=
    le_trans (mul_le_mul_right U live)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left N width))
  have norm := GaussianRationalReciprocal.bound_congr (fraction_is_radius_point A V hV) (.eqRefl _) (.eqRefl _)
    (fraction_bound A V (N*T) hV cap)
  have near := distance_congr (physical_gaussian (Γ := Γ) p h P j U V hP hV).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (spatial_coefficient p h q A V x hV)
  have raw := distance_mul_left_one hD (character_unit P j)
    (distance_mul_left_one hD norm (distance_radius_mono_same hD (spatial_error_monotone p h q A (U*N) x index) near))
  have left : Γ ⊢[PRAAx] qmul w (weightedEntry p c d P j) ≐ qmul C (qmul s g) :=
    (qmul_associative w C (qmul u g)).eqSymm.eqTrans
      (((qmul_shuffle w C u g).eqTrans
        (qmul_congr (physical_coordinate P j U V hP hV) (.eqRefl _))).eqTrans
        ((qmul_commutative s (qmul C g)).eqTrans
          ((qmul_associative C g s).eqTrans (qmul_congr (.eqRefl C) (qmul_commutative g s)))))
  exact distance_congr left.eqSymm (named_row p P i U V x hV).eqSymm (one_mul _) (.eqRefl _) raw

/-- One finite positive half of the physical theta is observed on the
conductor grid. Both endpoint coefficients vanish exactly. -/
theorem spatial_positive (p h q P K U V T x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (hV : Γ ⊢[PRAAx] le one V) (width : Γ ⊢[PRAAx] le U (T*V)) :
    let N := P*K
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (fraction (P*U) V) (positivePrefix p c d P N))
      (thetaSum plainBody N P U V one p zero x)
      (N*((N*T)*spatialError p h q (U*N) x)) (coefficientUnits p h q) := by
  intro N c d
  let z := params p c d P
  let w := fraction (P*U) V
  let F := shiftBody weightedBody
  let G := primeThetaBody (originalBody plainBody)
  let X := pairT P (originalData U V one p zero x)
  let B := (N*T)*spatialError p h q (U*N) x
  have hP := Common.one_le_of_pos (Common.pos_of_two_le hp.andE₁)
  have hD := coefficient_units_positive (Γ := Γ) p h q
  have rows : Γ ⊢[PRAAx] distanceBounded (sum (multiplyBody F) N (pairT w z)) (sum G N X)
      (N*B) (coefficientUnits p h q) := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    ipra_enter [live] with [hP, hV, width] using [N, c, d, z, w, X, B, Syn.shift, subst_numeratorSquare, subst_denominatorSquare,
      subst_params, subst_fraction, subst_originalData, subst_pairT, subst_spatialError, subst_coefficientUnits, PTm.subst_mul]
    ipra_scope i sh Δ
    let a := numeratorSquare (sh h) (sh P) (sh U)
    let b := denominatorSquare (sh h) (sh V)
    let z' := params (sh p) a b (sh P)
    have left := (multiply_body_at (Γ := Δ) F (fraction (sh P*sh U) (sh V)) i z').eqTrans
      (qmul_congr (.eqRefl _) (by simpa only [F, inst2_shiftBody] using weighted_at (Γ := Δ) (sh p) a b (sh P) (succ i)))
    exact distance_congr left.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (spatial_row (sh p) (sh h) (sh q) (sh P) i (sh U) (sh V) (sh P*sh K) (sh T) (sh x) hP hV width live)
  have fold := (sum_multiply (Γ := Γ) F w N z).eqTrans (qmul_congr (.eqRefl _) (shifted_prefix p c d P K hp))
  exact distance_congr fold (.eqRefl _) (.eqRefl _) (.eqRefl _) rows

/-- The rescaled spatial residue sum compares with twice the original
ordinary theta at the very same Gaussian observation clock. -/
theorem spatial_bilateral (p h q P K U V T x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hV : Γ ⊢[PRAAx] le one V) (width : Γ ⊢[PRAAx] le U (T*V)) :
    let N := P*K
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let y := thetaSum plainBody N P U V one p zero x
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (residueSum p c d P K)) (GaussianRationalHorner.qadd y y)
      (two*(N*((N*T)*spatialError p h q (U*N) x))) (coefficientUnits p h q) := by
  intro N c d y
  let S := positivePrefix p c d P N
  let v := fraction (P*U) V
  have read := (qmul_congr (Γ := Γ) (.eqRefl v) (residue_sum_as_positive_pair p c d P K hp odd class7)).eqTrans
    (qmul_add v S S)
  have half := spatial_positive p h q P K U V T x hp hV width
  exact distance_congr read.eqSymm (.eqRefl _) (by unfold N; ipra_ring) (.eqRefl _)
    (qsum_distance_add_same (coefficient_units_positive p h q) half half)

#print axioms physical_coordinate
#print axioms physical_gaussian
#print axioms spatial_bilateral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialNamed
