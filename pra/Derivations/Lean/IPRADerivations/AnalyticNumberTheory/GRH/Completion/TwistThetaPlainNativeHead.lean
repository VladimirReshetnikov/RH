import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaLowTimeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinTransposition
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.LowTime.GaussianEulerLowTimePowerBound

/-! Direct bounds on the actual finite plain Mellin rows below time one.
They use the coefficient cutoff of the stored polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPlainNativeHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient subst_coefficient)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left bounded_product_one_right)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_bounded)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes amplitude_at)
open TwistThetaCandidateReadback (primeThetaBody primeCharacter)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaGammaLowTimeNorm (parity_one_time_cap)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (precision)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum character_unit)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightMellinPolynomial (logCap)
open TwistThetaRightOriginGrid (originGrid gridBody cell_at)
open TwistThetaRightPhase (rawPhase gridData subst_gridData)
open TwistThetaStripMellinTransposition (namedOrigin namedPhaseBody named_origin_cell named_origin_polynomial_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At an arbitrary original clock, the low-time Mellin power is at most
twice the reciprocal time. -/
theorem low_power_norm (a V p w R B : PTm n)
    (source : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source w R B two a V) :
    Γ ⊢[PRAAx] bounded (rawPhase p w B a V) (two*V) a := by
  let U := unit p
  have ha := source.andE₂.andE₁.andE₁
  have below := source.andE₂.andE₂
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have fit : Γ ⊢[PRAAx] le a (V*U) :=
    le_trans below (le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hU))
  have paid : Γ ⊢[PRAAx] le ((V*U+a)*a) ((two*V)*(a*U)) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_right a (add_le_add_left (V*U) fit))
  exact bounded_radius_mono _ _ _ _ _ (positive_product a U ha hU) ha paid
    (GaussianEulerLowTimePowerBound.original_power_bound p w R B two a V source)

private theorem theta_coefficient_caps (f : PTm 2) (N d a V p x z i : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hV : Γ ⊢[PRAAx] le one V)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    let cell := inst2 (primeThetaBody (originalBody f)) i (pairT d (originalData a V one p x z))
    Γ ⊢[PRAAx] bounded cell one one ⋏ bounded cell (N*a) V := by
  intro cell
  let k := succ i
  have hk := Common.one_le_succ (Γ := Γ) i
  have coefficient := bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
    (bounded_product_one_right (le_refl one) (character_unit d k) (amplitude_at f N x i amp hi))
  have plain := (sample_bounds (k*a) V one z p (positive_product k a hk ha) hV (le_refl one)).andE₁
  have small := parity_one_time_cap (k*a) V z p hV
  have simple := bounded_radius_mono_same hV (mul_le_mul_right a hi) small
  have read := prime_sample_at (Γ := Γ) f i d a V one p x z
  ipra_split
  · exact bound_congr read.eqSymm (one_mul one) (.eqRefl _)
      (bounded_product_one_right (le_refl one) coefficient plain)
  · exact bound_congr read.eqSymm (one_mul _) (.eqRefl _)
      (bounded_product_one_left hV coefficient simple)

theorem theta_row_norm (f : PTm 2) (N d a V p x z : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hV : Γ ⊢[PRAAx] le one V)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d a V one p x z) N one ⋏
      bounded (thetaSum f N d a V one p x z) (N*(N*a)) V := by
  let f₀ := primeThetaBody (originalBody f)
  let y := pairT d (originalData a V one p x z)
  have unitRows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f₀ (var 0) (Syn.shift y)) (Syn.shift one) (Syn.shift one)) := by
    ipra_enter [hi] with [ha, hV, amp] using [y, subst_originalData, subst_unitAmplitudes]
    ipra_scope i sh Δ
    exact (theta_coefficient_caps (Γ := Δ) f (sh N) (sh d) (sh a) (sh V) (sh p) (sh x) (sh z) i ha hV amp hi).andE₁
  have timeRows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f₀ (var 0) (Syn.shift y)) (Syn.shift (N*a)) (Syn.shift V)) := by
    ipra_enter [hi] with [ha, hV, amp] using [y, subst_originalData, subst_unitAmplitudes]
    ipra_scope i sh Δ
    exact (theta_coefficient_caps (Γ := Δ) f (sh N) (sh d) (sh a) (sh V) (sh p) (sh x) (sh z) i ha hV amp hi).andE₂
  ipra_split
  · exact bound_congr (.eqRefl _) (Common.mul_one_right N) (.eqRefl _)
      (qsum_bounded f₀ N y one one (le_refl one) unitRows)
  · exact qsum_bounded f₀ N y (N*a) V hV timeRows

#print axioms low_power_norm
#print axioms theta_row_norm

set_option maxHeartbeats 700000 in
/-- Direct native low-time prefix bound on the original mesh. The
parity-one sample supplies one factor of time per coefficient. -/
theorem named_head_norm (f : PTm 2) (H N d V p x z r w R B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (short : Γ ⊢[PRAAx] le H V)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (low : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    Γ ⊢[PRAAx] bounded (namedOrigin f H N d V one p x z r w B) (H*(two*(N*N))) V := by
  let y := gridData r w B V
  let data := TwistThetaRightOriginGrid.gridData N d V one p x z y
  let t := gridBody f namedPhaseBody
  change Γ ⊢[PRAAx] bounded (sum t H data) (H*(two*(N*N))) V
  apply qsum_bounded t H data (two*(N*N)) V hV
  ipra_enter [hi] with [hV, short, amp, low]
    using [data, y, TwistThetaRightOriginGrid.subst_gridData, subst_gridData, subst_unitAmplitudes,
      GaussianEulerLowerPowerCoefficients.subst_source, subst_shifted]
  ipra_scope i sh Δ
  let a := succ i
  let m := radiusPoint one (sh V)
  let θ := thetaSum f (sh N) (sh d) a (sh V) one (sh p) (sh x) (sh z)
  let power := rawPhase (sh r) (shifted (sh w) (sh B)) (sh B) a (sh V)
  have ha : Δ ⊢[PRAAx] le one a := Common.one_le_succ i
  have source : Δ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source (shifted (sh w) (sh B))
      (sh R) (sh B) two a (sh V) := .andI low (.andI (.andI ha hV) (le_trans hi short))
  have theta := (theta_row_norm f (sh N) (sh d) a (sh V) (sh p) (sh x) (sh z) ha hV amp).andE₂
  have weighted := bounded_product m θ one (sh V) (sh N*(sh N*a)) (sh V) hV hV (radius_bounded one (sh V) hV) theta
  have hVV := positive_product _ _ hV hV
  have combined := bounded_product (qmul m θ) power _ _ (two*sh V) a hVV ha weighted
    (low_power_norm a (sh V) (sh r) (shifted (sh w) (sh B)) (sh R) (sh B) source)
  have numerator : Δ ⊢[PRAAx] (one*(sh N*(sh N*a))*(two*sh V))*sh V ≐
      (two*(sh N*sh N))*((sh V*sh V)*a) := by ipra_ring
  have paid := bounded_radius_mono _ _ _ _ _ (positive_product _ _ hVV ha) hV
    (le_congr numerator.eqSymm (.eqRefl _) (le_refl _)) combined
  have read := (cell_at (Γ := Δ) f namedPhaseBody i (sh N) (sh d) (sh V) one (sh p) (sh x) (sh z)
    (gridData (sh r) (sh w) (sh B) (sh V))).eqTrans
    (named_origin_cell f i (sh N) (sh d) (sh V) one (sh p) (sh x) (sh z) (sh r) (sh w) (sh B) hV)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) paid

set_option maxHeartbeats 600000 in
/-- The original stored prefix has a direct polynomial bound from the
finite theta rows and their paid affine Taylor approximation. -/
theorem stored_head_norm (f : PTm 2) (H N d V p x z M L r w R B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (short : Γ ⊢[PRAAx] le H V)
    (hB : Γ ⊢[PRAAx] le one B)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (low : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (logCap H V) L) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomial f H N d V one p x z M L r) (centered (shifted w B) B))
      (num 5*H*(N*N)) V := by
  have caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift d)) (succ (var 0)) (Syn.shift V)
        (Syn.shift (one : PTm n)) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift N) one) := by
    ipra_enter [_hi] with [hV, amp] using [subst_thetaSum, subst_unitAmplitudes]
    ipra_scope i sh Δ
    exact (theta_row_norm f (sh N) (succ (sh d)) (succ i) (sh V) (sh p) (sh x) (sh z)
      (Common.one_le_succ i) hV amp).andE₁
  have approx := named_origin_polynomial_distance f H N d V one p x z M L r w B N hB hV disk logs caps
  have actual := named_head_norm f H N (succ d) V p x z (precision M r) w R B hV short amp low
  have hU := unit_positive (Γ := Γ) r
  have bigger : Γ ⊢[PRAAx] le V (V*unit r) :=
    le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hU)
  have hDen := positive_product _ _ hV hU
  have replacement := distance_radius_mono_den hV bigger (distance_symmetric _ _ _ _ hDen approx)
  have norm := norm_from_distance_same hV replacement actual
  have cost : Γ ⊢[PRAAx] le (H*(N*num 3)+H*(two*(N*N))) (num 5*H*(N*N)) := by
    have grow : Γ ⊢[PRAAx] le N (N*N) :=
      le_congr (Common.mul_one_right N) (.eqRefl _) (mul_le_mul_left N hN)
    exact le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right (H*(two*(N*N))) (mul_le_mul_right (H*num 3) grow))
  exact GaussianCoefficientNameBounds.bounded_radius_mono_same hV cost norm

#print axioms named_head_norm
#print axioms stored_head_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPlainNativeHead
