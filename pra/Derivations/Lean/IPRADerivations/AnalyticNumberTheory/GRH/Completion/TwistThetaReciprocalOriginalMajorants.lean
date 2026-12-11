import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorRowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalErrorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand

/-! A native Poisson comparison of the raw theta samples supplies
every majorant of the reversed original compact low-time Mellin fold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalMajorants

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianEulerIntegrandName (source)
open GaussianRationalAxisMajorant (rows dominates_congr)
open GaussianRationalFiniteSumReversal (reverseBody)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocalFoldMajorant (scaledWeightedBody scaledWeightedData)
open GaussianRationalReciprocalLattice (timeIndex subst_timeIndex)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius fine_power_clock_paid)
open TwistThetaLeftMellinPowerNorm (halfReal subst_halfReal)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaReciprocalDetectorRowBound (original_row_dominated strip_original_row_dominated)
open TwistThetaReciprocalDetectorRows (tagBody tagData subst_tagData)
open TwistThetaReciprocalErrorSchedule (reflected_error_paid)
open TwistThetaReciprocalOriginalRows (originalBody originalData reversed_original_at subst_originalData)
open TwistThetaTailIntegrand (theta_bound)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst weightedNorm [GaussianRationalMetric.subst_qnormSq, subst_fraction]

def observationError (T H : PTm n) : PTm n := fraction one ((T*T)*(two*(H*H)))
ipra_subst observationError [subst_fraction]

def poissonAt (f g : PTm 2) (P V A L N S prime k p q x y z T H i : PTm n) : Fm PTm n :=
  let b := timeIndex A L i
  let low := thetaSum f N (succ prime) b V k p x z
  let high := thetaSum g S (succ prime) V (P*b) k q y z
  rationalLE (weightedNorm low b V) (add (weightedNorm high V (P*b)) (observationError T H))

ipra_subst poissonAt [subst_timeIndex, subst_thetaSum, subst_weightedNorm, subst_observationError]

def poissonRows (f g : PTm 2) (P V A L N S prime k p q x y z T H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ poissonAt f g (Syn.shift P) (Syn.shift V) (Syn.shift A) (Syn.shift L)
    (Syn.shift N) (Syn.shift S) (Syn.shift prime) (Syn.shift k) (Syn.shift p) (Syn.shift q) (Syn.shift x)
    (Syn.shift y) (Syn.shift z) (Syn.shift T) (Syn.shift H) (var 0))

ipra_subst poissonRows [subst_poissonAt, Syn.subst_shift, Syn.shift_subst]

open GaussianRationalFiniteSumReversal (subst_data)

-- The partition's payload uses the same weighted constructor on every row.
ipra_subst scaledWeightedData [GaussianPositiveRationalLogarithm.subst_fraction,
  GaussianRationalReciprocalComparison.subst_weightedData]

set_option maxHeartbeats 650000 in
/-- The original uniform row fold reads the reflected Poisson premise
at every right endpoint. Both coefficient cutoffs are independent. -/
theorem original_rows_dominated_at_phase (f g : PTm 2) (P V A L N S prime k p q x y z T H Hpow w R B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow)
    (phase : Γ ⊢[PRAAx] halfReal w B ⋎ GaussianEulerLowerPowerCoefficients.source w R B two)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H) :
    Γ ⊢[PRAAx] rows (reverseBody (originalBody f)) (scaledWeightedBody (tagBody g)) L
      (GaussianRationalFiniteSumReversal.data L (originalData N prime A V k p x z Hpow V w B))
      (scaledWeightedData P V A L (tagData P V A L S prime k q y z H)) := by
  unfold rows
  ipra_enter [hi] with [hP, hV, hA, hN, hT, hH, hB, powerLate, phase, below, conductor, hk, coef, poisson]
    using [subst_data, subst_originalData, subst_scaledWeightedData, subst_tagData, subst_halfReal,
      subst_unitAmplitudes, subst_poissonRows, Fm.subst_or, GaussianEulerLowerPowerCoefficients.subst_source]
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh L) :: Γ.map Fm.shift
  let b := timeIndex (sh A) (sh L) i
  let s := powerPrecision (sh V) (sh Hpow)
  let low := thetaSum f (sh N) (succ (sh prime)) b (sh V) (sh k) (sh p) (sh x) (sh z)
  let C := thetaRadius (sh V)
  have hb : Δ ⊢[PRAAx] le one b := le_trans hA (le_add_right (sh A) _)
  have time : Δ ⊢[PRAAx] le (b*sh T) (sh V) :=
    le_trans (mul_le_mul_right (sh T) (add_le_add_left (sh A) (Common.monus_le_self (sh L) i))) below
  have support : Δ ⊢[PRAAx] source (sh w) (sh B) b (sh V) := .andI hB (.andI hb hV)
  have hbb : Δ ⊢[PRAAx] le one (b*b) := positive_product b b hb hb
  have cap : Δ ⊢[PRAAx] bounded low C one :=
    bounded_radius_mono _ _ _ _ _ hbb (le_refl one)
      (le_congr (Common.mul_one_right C).eqSymm (.eqRefl _) (by ipra_le! with [hbb]))
      (theta_bound f (sh N) (succ (sh prime)) b (sh V) (sh k) (sh p) (sh x) (sh z) hN hb hV hk coef)
  have upper : Δ ⊢[PRAAx] lt i (sh L) ⟶ poissonAt f g (sh P) (sh V) (sh A) (sh L) (sh N) (sh S)
      (sh prime) (sh k) (sh p) (sh q) (sh x) (sh y) (sh z) (sh T) (sh H) i := by
    have shifted : Δ ⊢[PRAAx] poissonRows f g (sh P) (sh V) (sh A) (sh L) (sh N) (sh S) (sh prime)
        (sh k) (sh p) (sh q) (sh x) (sh y) (sh z) (sh T) (sh H) := poisson
    have seen := shifted.allE i
    simp only [Fm.subst_imp, subst_lt, subst_poissonAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at seen
    exact seen
  have actual := upper.impE hi
  have clock := fine_power_clock_paid (Γ := Δ) (sh V) (sh Hpow)
  have enough : Δ ⊢[PRAAx] le (num 4*(C*C)*(sh H*sh H)) (two*(C*C)*(sh Hpow*sh Hpow)) :=
    le_trans (by ipra_le! : Δ ⊢[PRAAx] le (num 4*(C*C)*(sh H*sh H)) (two*(C*C)*((two*sh H)*(two*sh H))))
      (mul_le_mul_left (two*(C*C)) (Common.mul_le_mul powerLate powerLate))
  have step : Δ ⊢[PRAAx] le (num 4*(C*C)*(sh H*sh H)) (one*one*unit s) :=
    le_trans enough (le_congr (.eqRefl _) (by ipra_ring) clock)
  have error := reflected_error_paid (sh P) (sh V) b (sh T) (observationError (sh T) (sh H)) s C one (sh H)
    hV hT (le_refl one) hH time conductor (RationalArgmin.reflexive _) step
  have read := reversed_original_at f i (sh N) (sh prime) (sh A) (sh V) (sh k) (sh p) (sh x)
    (sh z) (sh Hpow) (sh V) (sh w) (sh B) (sh L) hi
  refine dominates_congr read.eqSymm (.eqRefl _) ?_
  have bV : Δ ⊢[PRAAx] le b (sh V) :=
    le_trans (le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b hT)) time
  ipra_cases phase as [left, strip] with [hP, hA, hi, hH, cap, support, actual, error, hb, hV, bV]
  · exact original_row_dominated g low s (sh w) (sh B) (sh P) (sh V) (sh A) (sh L) i (sh S)
      (sh prime) (sh k) (sh q) (sh y) (sh z) (sh H) C one (observationError (sh T) (sh H))
      hP hA hi (le_refl one) hH left cap support actual error
  · exact strip_original_row_dominated g low s (sh w) (sh R) (sh B) (sh P) (sh V) (sh A) (sh L) i (sh S)
      (sh prime) (sh k) (sh q) (sh y) (sh z) (sh H) C one (observationError (sh T) (sh H))
      hP hA hi (le_refl one) hH cap (.andI strip (.andI (.andI hb hV) bV)) actual error

/-- At real part one half the compact bound uses the exact power norm. -/
theorem original_rows_dominated (f g : PTm 2) (P V A L N S prime k p q x y z T H Hpow w B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow) (half : Γ ⊢[PRAAx] halfReal w B)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H) :
    Γ ⊢[PRAAx] rows (reverseBody (originalBody f)) (scaledWeightedBody (tagBody g)) L
      (GaussianRationalFiniteSumReversal.data L (originalData N prime A V k p x z Hpow V w B))
      (scaledWeightedData P V A L (tagData P V A L S prime k q y z H)) :=
  original_rows_dominated_at_phase f g P V A L N S prime k p q x y z T H Hpow w zero B
    hP hV hA hN hT hH hB powerLate (.orI₁ half) below conductor hk coef poisson

#print axioms original_rows_dominated_at_phase
#print axioms original_rows_dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalMajorants
