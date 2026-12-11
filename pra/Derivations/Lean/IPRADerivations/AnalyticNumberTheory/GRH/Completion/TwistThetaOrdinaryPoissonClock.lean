import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCompactReflectedTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.SpecializeTactic

/-! A cofinal compact Poisson comparison can choose an independently
late low Gaussian clock, then return to the stored chart's clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianNamedSmallPerturbationTransport (budgetDenominator denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCompactPoissonTruncation (weighted_square_distance squared_order_of_distance)
open TwistThetaCompactReflectedTruncation (stored_compact_rows)
open TwistThetaGammaStripChart (radius)
open TwistThetaNativeReciprocalSchedule (coefficient_clock_paid)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryRightGammaFactor (phaseClock)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPanelIntegralBound (panelPrecision)
open TwistThetaPanelSchedule (precision_paid)
open TwistThetaPanelVariation (smallPanel rowNumerator original_theta_panel_variation)
open TwistThetaReciprocalOriginalMajorants (poissonRows subst_poissonRows subst_poissonAt observationError)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaRightGridSchedule (commonClock reciprocal_clock_paid)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaWeightedNormVariation (weightedNorm)
open RationalArithmetic (add)
open CountedDiskDyadicLog (same_fraction_add)
open RationalAlgebra (add_associative)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalConvexClockRescale (fraction_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Specialize literal panel variation to one fixed positive time,
permitting any later Gaussian observation clock. -/
theorem original_theta_clock_distance (f : PTm 2) (N d U V j p q x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (late : Γ ⊢[PRAAx] le p q) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N d U V j p x z) (thetaSum f N d U V j q x z)
      (num 32*(N*N)) (unit p) := by
  let E := unit p
  let F := unit q
  let D := budgetDenominator p q (V*V)
  have hE : Γ ⊢[PRAAx] le one E := unit_positive p
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive p q _ (positive_product V V hV hV)
  have width : Γ ⊢[PRAAx] smallPanel N zero V z := by unfold smallPanel; ipra_le!
  have raw := original_theta_panel_variation f N d U zero V j p q x z hN hV hj
    (le_congr (add_zero U).eqSymm (.eqRefl _) time) width coef
  have read : Γ ⊢[PRAAx] thetaSum f N d (U+zero) V j p x z ≐ thetaSum f N d U V j p x z := by
    ipra_congr (thetaSum f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl N, .eqRefl d, add_zero U, .eqRefl V, .eqRefl j, .eqRefl p, .eqRefl x, .eqRefl z]
      using [subst_thetaSum]
  have cap : Γ ⊢[PRAAx] le (E+F) (two*F) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right F (GaussianExponentialReference.unit_monotone late))
  have paid : Γ ⊢[PRAAx] le ((N*rowNumerator N zero V z p q)*E) ((num 32*(N*N))*D) :=
    le_congr (by dsimp only [rowNumerator, E]; ipra_ring) (by dsimp only [D, E, F, budgetDenominator]; ipra_ring)
      (mul_le_mul_left (num 16*N*N*(V*V)*E) cap)
  exact distance_radius_mono _ _ _ _ _ _ hD hE paid (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) raw)

set_option maxHeartbeats 780000 in
/-- The two existing stored clocks pay the change from the original
plain Gaussian clock to a later cofinal one on the compact interval. -/
theorem scheduled_clock_paid (t z Y C H : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hH : Γ ⊢[PRAAx] le H (num 64)) :
    let J := uniformSchedule t z Y C
    let N := J.columns
    let M := num 48*(t*t)
    let E := (t*t)*(num 16*(H*H))
    Γ ⊢[PRAAx] le ((((M+M)*(num 32*(N*N)))*E)) (unit J.rowClock) := by
  intro J N M E
  let S := coefficientCutoff t
  let P := accuracyDenominator t
  let A := lowerTime t Y
  let B := upperTime t Y
  let k := frozenClockCap (binaryLength P) Y A B z
  let G := commonClock N P (radius Y) A B J.timeDenominator
  let F := polynomialRowFloor t z Y A B k C
  let w := phaseClock (binaryLength P) Y A B
  have inverse : Γ ⊢[PRAAx] le (num 14*(N*N)) (unit G) :=
    coefficient_clock_paid N P G (reciprocal_clock_paid N P (radius Y) A B J.timeDenominator G (le_refl G))
  have floor : Γ ⊢[PRAAx] le (panelPrecision S t) F :=
    (polynomial_row_payments t z Y A B k C F (le_refl F)).andE₁
  have panel : Γ ⊢[PRAAx] le (panelPrecision S t) (unit F) := precision_paid S (num 4*rootScale t) F floor
  have Slarge : Γ ⊢[PRAAx] le (num 16*(t*t)) S := by
    have factor : Γ ⊢[PRAAx] le (num 16) (num 16384*t) := by ipra_le! with [ht]
    exact le_congr (.eqRefl _) (by unfold S coefficientCutoff; ipra_ring) (mul_le_mul_right (t*t) factor)
  have panelLower : Γ ⊢[PRAAx] le ((num 64*(num 16*(t*t))*(num 16*(t*t)))*(num 4*num 4096)) (panelPrecision S t) := by
    have factor : Γ ⊢[PRAAx] le (num 4*num 4096) (num 4*rootScale t) := by ipra_le! with [ht] using [rootScale]
    have square := Common.mul_le_mul (mul_le_mul_left (num 64) Slarge) Slarge
    exact Common.mul_le_mul square factor
  have charge : Γ ⊢[PRAAx] le (((M+M)*(num 32*(N*N)))*E) ((num 14*(N*N))*panelPrecision S t) := by
    have enlarge := mul_le_mul_left ((M+M)*(num 32*(N*N)))
      (mul_le_mul_left ((t*t)*num 16) (sq_le_sq hH))
    have lhs : Γ ⊢[PRAAx] (((M+M)*(num 32*(N*N)))*E) ≐
        ((M+M)*(num 32*(N*N)))*(((t*t)*num 16)*(H*H)) := by unfold E; ipra_ring
    have paid : Γ ⊢[PRAAx]
        le (((M+M)*(num 32*(N*N)))*(((t*t)*num 16)*(num 64*num 64)))
          ((num 14*(N*N))*((num 64*(num 16*(t*t))*(num 16*(t*t)))*(num 4*num 4096))) := by
      unfold M
      ipra_le!
    exact le_trans (le_congr lhs.eqSymm (.eqRefl _) enlarge)
      (le_trans paid (mul_le_mul_left (num 14*(N*N)) panelLower))
  have clock : Γ ⊢[PRAAx] le (G+F) J.rowClock := add_le_add_right F (le_add_right G w)
  have read : Γ ⊢[PRAAx] unit G*unit F ≐ unit (G+F) := by ipra_pow_eq using [unit]
  exact le_trans charge (le_trans (le_congr (.eqRefl _) read (Common.mul_le_mul inverse panel))
    (GaussianExponentialReference.unit_monotone clock))

/-- Return the compact low-time finite weighted norm to the original
stored clock, spending only one rational error from its paid budget. -/
theorem stored_plain_order_at_clock (P N d U V t H p q z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (ht : Γ ⊢[PRAAx] le one t) (hH : Γ ⊢[PRAAx] le one H) (time : Γ ⊢[PRAAx] le U V)
    (late : Γ ⊢[PRAAx] le p q) (conductor : Γ ⊢[PRAAx] le P (t*t))
    (start : Γ ⊢[PRAAx] le V ((num 16*P)*U))
    (room : Γ ⊢[PRAAx] le ((((num 48*(t*t))+(num 48*(t*t)))*(num 32*(N*N)))*((t*t)*(num 16*(H*H)))) (unit p)) :
    let low := thetaSum plainBody N d U V one p zero z
    let high := thetaSum plainBody N d U V one q zero z
    let E := (t*t)*(num 16*(H*H))
    Γ ⊢[PRAAx] rationalLE (weightedNorm low U V) (add (weightedNorm high U V) (fraction one E)) := by
  intro low high E
  let M := num 48*(t*t)
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product t t ht ht)
      (positive_product _ _ (by ipra_pos) (positive_product H H hH hH))
  have scaled : Γ ⊢[PRAAx] le (num 3*V) (M*U) := by
    have read : Γ ⊢[PRAAx] num 3*((num 16*(t*t))*U) ≐ M*U := by unfold M; ipra_ring
    exact le_congr (.eqRefl _) read (mul_le_mul_left (num 3)
      (le_trans start (mul_le_mul_right U (mul_le_mul_left (num 16) conductor))))
  have cap (r : PTm n) : Γ ⊢[PRAAx] bounded (thetaSum plainBody N d U V one r zero z) M one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) scaled)
      (theta_origin_bound plainBody N d U V one r zero z hN hU hV (le_refl one) (plain_unit_amplitudes N zero))
  have wide : Γ ⊢[PRAAx] le U (num 16*V) := le_trans time (by ipra_le!)
  have near := original_theta_clock_distance plainBody N d U V one p q zero z hN hV (le_refl one) wide late
    (plain_unit_amplitudes N zero)
  have hC := unit_positive (Γ := Γ) p
  have squared := weighted_square_distance low high U V one M M (num 32*(N*N)) (unit p) hV hC
    (le_congr (.eqRefl _) (one_mul V).eqSymm time) (cap p) (cap q) near
  have paid : Γ ⊢[PRAAx] le ((one*((M+M)*(num 32*(N*N))))*E) (one*unit p) :=
    le_congr (by unfold M E; ipra_ring) (one_mul _).eqSymm room
  exact squared_order_of_distance low high U V one E hE (distance_radius_mono _ _ _ _ _ _ hC hE paid squared)

set_option maxHeartbeats 900000 in
/-- A compact comparison at the exact two cutoffs and a later low
clock yields the original stored-clock comparison for the detector. -/
theorem restore_low_clock (P d t z Y C S A L p q H : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hH : Γ ⊢[PRAAx] le one H) (Hsmall : Γ ⊢[PRAAx] le H (num 64))
    (hA : Γ ⊢[PRAAx] le one A) (conductor : Γ ⊢[PRAAx] le P (t*t)) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let N := J.columns
    let r := J.rowClock
    (Γ ⊢[PRAAx] le one V) → (Γ ⊢[PRAAx] le one N) → (Γ ⊢[PRAAx] le ((A+L)*t) V) →
    (Γ ⊢[PRAAx] (num 16*P)*A ≐ V) → (Γ ⊢[PRAAx] le r p) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N S d one p q zero zero z t (two*H)) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N S d one r q zero zero z t H) := by
  intro J V N r hV hN below seam late extended
  have room := scheduled_clock_paid t z Y C H ht Hsmall
  unfold poissonRows
  ipra_enter [hi] with [ht, hH, hA, conductor, hV, hN, below, seam, late, extended, room]
    using [subst_poissonRows, GaussianCoefficientNameBounds.subst_unit]
  ipra_scope i sh Δ
  let b := timeIndex (sh A) (sh L) i
  let low := thetaSum plainBody (sh N) (succ (sh d)) b (sh V) one (sh r) zero (sh z)
  let high := thetaSum plainBody (sh N) (succ (sh d)) b (sh V) one (sh p) zero (sh z)
  let reflected := thetaSum plainBody (sh S) (succ (sh d)) (sh V) (sh P*b) one (sh q) zero (sh z)
  let W := weightedNorm reflected (sh V) (sh P*b)
  let E := (sh t*sh t)*(num 16*(sh H*sh H))
  let F := (sh t*sh t)*(two*((two*sh H)*(two*sh H)))
  let G := (sh t*sh t)*(num 4*(sh H*sh H))
  have first : Δ ⊢[PRAAx] le (sh A) b := le_add_right _ _
  have hb : Δ ⊢[PRAAx] le one b := le_trans hA first
  have fits : Δ ⊢[PRAAx] le (b*sh t) (sh V) :=
    le_trans (mul_le_mul_right (sh t) (add_le_add_left (sh A) (Common.monus_le_self (sh L) i))) below
  have time : Δ ⊢[PRAAx] le b (sh V) :=
    le_trans (le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b ht)) fits
  have start : Δ ⊢[PRAAx] le (sh V) ((num 16*sh P)*b) :=
    le_congr seam (.eqRefl _) (mul_le_mul_left (num 16*sh P) first)
  have close := stored_plain_order_at_clock (sh P) (sh N) (succ (sh d)) b (sh V) (sh t) (sh H) (sh r) (sh p) (sh z)
    hN hb hV ht hH time late conductor start room
  have input : Δ ⊢[PRAAx] poissonRows plainBody plainBody (sh P) (sh V) (sh A) (sh L) (sh N) (sh S)
    (sh d) one (sh p) (sh q) zero zero (sh z) (sh t) (two*sh H) := extended
  ipra_specialize input at i as comparison with [hi] using [subst_poissonAt]
  have now := transitive close
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ comparison (reflexive (fraction one E)))
  have hTT : Δ ⊢[PRAAx] le one (sh t*sh t) := positive_product _ _ ht ht
  have hHH : Δ ⊢[PRAAx] le one (sh H*sh H) := positive_product _ _ hH hH
  have twoH : Δ ⊢[PRAAx] le one (two*sh H) := positive_product _ _ Common.one_le_two hH
  have hE : Δ ⊢[PRAAx] le one E := positive_product _ _ hTT (positive_product _ _ (by ipra_pos) hHH)
  have hF : Δ ⊢[PRAAx] le one F :=
    positive_product _ _ hTT (positive_product _ _ Common.one_le_two (positive_product _ _ twoH twoH))
  have hG : Δ ⊢[PRAAx] le one G := positive_product _ _ hTT (positive_product _ _ (by ipra_pos) hHH)
  have clockErr : Δ ⊢[PRAAx] rationalLE (fraction one E) (fraction one G) :=
    fraction_order one E one G hE hG (by ipra_le! using [E, G])
  have prevErr : Δ ⊢[PRAAx] rationalLE (observationError (sh t) (two*sh H)) (fraction one G) :=
    fraction_order one F one G hF hG (by ipra_le! using [F, G])
  have double : Δ ⊢[PRAAx] add (fraction one G) (fraction one G) ≐ observationError (sh t) (sh H) := by
    let Z := (sh t*sh t)*(two*(sh H*sh H))
    have hZ : Δ ⊢[PRAAx] le one Z := positive_product _ _ hTT (positive_product _ _ Common.one_le_two hHH)
    have scale : Δ ⊢[PRAAx] fraction (one+one) G ≐ fraction (one*two) (Z*two) := by
      ipra_congr (fraction (var 0) (var 1) : PTm 2) with [(by ipra_ring), (by unfold G Z; ipra_ring)]
    exact (same_fraction_add one one G hG).eqTrans (scale.eqTrans (fraction_rescale one Z two hZ Common.one_le_two))
  have errors := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ prevErr clockErr
  have budget := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive W)
    (rationalLE_congr (.eqRefl _) double errors)
  exact transitive (rationalLE_congr (.eqRefl _) (add_associative W _ _) now) budget

/-- Both extended coefficient cutoffs and the later low observation are
removed before the compact comparison enters the detector. -/
theorem restore_extended_rows (P d t z Y C S A L p q H a b : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) t) (hP : Γ ⊢[PRAAx] le one P)
    (hH : Γ ⊢[PRAAx] le one H) (Hsmall : Γ ⊢[PRAAx] le H (num 64))
    (precision : Γ ⊢[PRAAx] le (two*H) t) (hA : Γ ⊢[PRAAx] le one A)
    (conductor : Γ ⊢[PRAAx] le P (t*t)) (highCut : Γ ⊢[PRAAx] le (coefficientCutoff t) S) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let N := J.columns
    let r := J.rowClock
    (Γ ⊢[PRAAx] le one V) → (Γ ⊢[PRAAx] le ((A+L)*t) V) → (Γ ⊢[PRAAx] (num 16*P)*A ≐ V) →
    (Γ ⊢[PRAAx] le r p) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L (N+a) (S+b) d one p q zero zero z t (num 4*(two*H))) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N S d one r q zero zero z t H) := by
  intro J V N r hV below seam late extended
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have cut : Γ ⊢[PRAAx] le (coefficientCutoff t) N := le_add_right _ _
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos with [ht] using [coefficientCutoff]) cut
  have hDouble := positive_product two H Common.one_le_two hH
  have truncated := stored_compact_rows P V A L N a S b d p q z t (two*H) large hDouble precision hP hA hV
    below seam conductor cut highCut extended
  exact (restore_low_clock P d t z Y C S A L p q H ht hH Hsmall hA conductor) hV hN below seam late truncated

#print axioms original_theta_clock_distance
#print axioms scheduled_clock_paid
#print axioms stored_plain_order_at_clock
#print axioms restore_low_clock
#print axioms restore_extended_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonClock
