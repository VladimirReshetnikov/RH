import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelTheta

/-! The retained twist at either parity has a paid Abel prefix up to the
exact seam of the full twisted conductor. Transfer the finite sum to
the stored polynomial using the same observation clock as the rest
of the uniform chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binary_length_correct)
open GeneratedExponentTables (count subst_count)
open RetainedPrimitivePacket (conductor subst_conductor)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCoefficientPhaseTransfer (subst_data)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards prefix_slice_logs)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedLogCap)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaReciprocalDirectHead (direct_head_prefix_bound)
open TwistThetaReciprocalOriginalPolynomial (sliceLogs original_slice_polynomial_distance)
open TwistThetaReciprocalOriginalRows (originalBody originalData)
open TwistThetaReciprocalOriginalSplit (zero_slice_evaluation)
open TwistThetaRetainedAbelBudget (factor subst_factor factor_scale conductor_bounds)
open TwistThetaRetainedAbelClock (columns_paid)
open TwistThetaRetainedAbelTheta (theta_bound)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedPrimitiveData (thetaParity data theta_parity_le_one selected_amplitudes)
open TwistThetaSquareRootMesh (scale subst_scale)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 650000 in
theorem original_head (Q o d s A L V N p z Hpow w R B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (hA : Γ ⊢[PRAAx] le one A) (clip : Γ ⊢[PRAAx] le L A)
    (hV : Γ ⊢[PRAAx] le one V) (hN : Γ ⊢[PRAAx] le one N)
    (paid : Γ ⊢[PRAAx] le N (unit s)) (late : Γ ⊢[PRAAx] le N (unit p))
    (seam : Γ ⊢[PRAAx] num 16*((conductor Q o*succ d)*A) ≐ V)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two) :
    Γ ⊢[PRAAx] bounded (sum (originalBody characterBody) L
      (originalData N d zero V (thetaParity Q o) p (data Q o s) z Hpow V w B))
      (num 40*factor (conductor Q o) (succ d)) one := by
  let P := conductor Q o*succ d
  let C := factor (conductor Q o) (succ d)
  have hq := (conductor_bounds Q o hQ ho).andE₁
  have hP := positive_product _ _ hq (Common.one_le_succ d)
  have positive : Γ ⊢[PRAAx] le one (num 16*P) := by ipra_pos with [hP]
  have inside : Γ ⊢[PRAAx] le A V :=
    le_congr (one_mul A) ((mul_assoc _ _ _).eqTrans seam) (mul_le_mul_right A positive)
  refine direct_head_prefix_bound characterBody P A L V C N d (thetaParity Q o) p (data Q o s)
    z Hpow w R B hP hA hV clip seam phase ?_
  ipra_enter [hi] with [hQ, ho, hp, odd, hq, clip, inside, hV, hN, paid, late] using [P, C,
    subst_count, subst_factor, subst_scale, subst_data, subst_thetaParity, subst_unit, subst_thetaSum,
    AnalyticNumberTheory.Fermat.subst_prime, par]
  ipra_scope i sh Δ shifting [Q, o, d, s, N, V, p, z]
  have shifted : Δ ⊢[PRAAx] gcd (conductor Q' o') (succ d') ≐ one := by
    simpa only [Q', o', d', sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      subst_conductor, one, PTm.subst_succ, PTm.subst_zero] using
      (cop.shift.wk : Δ ⊢[PRAAx] Fm.shift (gcd (conductor Q o) (succ d) ≐ one))
  have cap := theta_bound Q' o' (succ d') s' N' (succ i) V' p' z' hQ ho hp odd shifted hN
    (Common.one_le_succ i) hV (le_trans (le_trans hi clip) inside) paid late
  exact bounded_radius_mono_one (factor_scale (conductor Q' o') (succ d') hq) cap

set_option maxHeartbeats 900000 in
theorem stored_head (Q o d s t z Y C L w R B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (large : Γ ⊢[PRAAx] le (num 128) t) (size : Γ ⊢[PRAAx] le (conductor Q o*succ d) (t*t))
    (bits : Γ ⊢[PRAAx] le (detectorBits t) s)
    (hB : Γ ⊢[PRAAx] le one B) (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) (radius Y+one) one) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let r := J.rowClock
    let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
    let A := quo V (num 16*(conductor Q o*succ d))
    (Γ ⊢[PRAAx] le L I) → (Γ ⊢[PRAAx] le L A) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomial characterBody L J.columns d V (thetaParity Q o) r
      (data Q o s) z (radius Y+one) (storedLogCap t J) r) (centered w B))
      (one+num 40*factor (conductor Q o) (succ d)) one) := by
  intro J V r I A clip inside
  let E := storedLogCap t J
  let H := unit r
  have hP := positive_product _ _ (conductor_bounds Q o hQ ho).andE₁ (Common.one_le_succ d)
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  ipra_rcases (head_chart_guards (conductor Q o*succ d) t z Y C hP ht size)
    as ⟨hV, hN, clock, _, short, hA, seam, paid⟩
  have native := original_head Q o d s A L V J.columns r z H w R B hQ ho hp odd cop hA inside hV hN
    (columns_paid t s large bits) clock seam phase
  have late : Γ ⊢[PRAAx] le r (powerPrecision V H) := by
    apply le_of_pw_two_le
    have budget := (binary_length_correct (Γ := Γ) (two*(thetaRadius V*thetaRadius V)*(H*H))).andE₁
    have rest : Γ ⊢[PRAAx] le one (two*(thetaRadius V*thetaRadius V)*H) := by
      ipra_pos with [hV, unit_positive r] using [H, thetaRadius]
    exact le_trans (le_congr (one_mul H) (mul_assoc _ _ _) (mul_le_mul_right H rest)) budget
  have logs : Γ ⊢[PRAAx] sliceLogs zero L V E :=
    prefix_slice_logs zero L I V E (le_congr (zero_add L).eqSymm (.eqRefl _) clip) (le_add_right _ _)
  have coeffs := (selected_amplitudes Q o s J.columns (Common.pos_of_one_le hQ) ho).andE₁
  have far := original_slice_polynomial_distance characterBody zero L J.columns d V (thetaParity Q o) r
    (data Q o s) z H w B (radius Y+one) E r hN hV hB (theta_parity_le_one Q o)
    coeffs disk logs late (le_trans clip short)
  have taylor := le_trans (mul_le_mul_left (num 5*thetaRadius V) ht) paid
  have close := distance_radius_mono _ _ _ _ _ _ (unit_positive r) (le_refl one)
    (le_congr (.eqRefl _) (one_mul _).eqSymm taylor) far
  have bound := norm_from_distance_same (le_refl one) (distance_symmetric _ _ one one (le_refl _) close) native
  exact bound_congr (zero_slice_evaluation characterBody L J.columns d V (thetaParity Q o) r
    (data Q o s) z (radius Y+one) E r (centered w B)) (.eqRefl _) (.eqRefl _) bound

#print axioms original_head
#print axioms stored_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelHead
