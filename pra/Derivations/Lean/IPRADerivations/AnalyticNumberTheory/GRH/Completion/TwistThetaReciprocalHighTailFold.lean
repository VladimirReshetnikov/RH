import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalHighTailNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalMajorants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowCell

/-! The original positive right endpoints in the reflected high-time
tail have a common norm bound. Summing their original uniform weights
pays the entire head with 1/16. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHighTailFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteSumReversal (reverseBody sum_reverse subst_data)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (reflexive transitive)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision fine_power_clock_paid)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalHighTailNorm (original_high_tail_bound)
open TwistThetaReciprocalOriginalMajorants (poissonRows poissonAt subst_poissonRows subst_poissonAt observationError)
open TwistThetaReciprocalOriginalRows (originalBody originalData reversed_original_at subst_originalData)
open TwistThetaStripMollifierLowCell (cell_squared_bound)
open TwistThetaStripMollifierLowPower (original_squared_upper)
open TwistThetaTailIntegrand (theta_bound)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 850000 in
/-- The original head of length L is bounded by 1/16 whenever all its
positive right endpoints have reflected time at least 16. This
holds throughout the strip of real part at least one half. -/
theorem high_tail_fold_bound (f g : PTm 2) (P V L N S prime k p q x y z Hpow w R B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (head : Γ ⊢[PRAAx] le (num 16*(P*L)) V)
    (clock : Γ ⊢[PRAAx] le two Hpow)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V zero L N S prime k p q x y z V two) :
    Γ ⊢[PRAAx] bounded (sum (originalBody f) L (originalData N prime zero V k p x z Hpow V w B)) one (num 16) := by
  let d := originalData N prime zero V k p x z Hpow V w B
  let f' := reverseBody (originalBody f)
  let y' := GaussianRationalFiniteSumReversal.data L d
  have total : Γ ⊢[PRAAx] bounded (sum f' L y') (L*P) V := by
    apply QSumTactics.qsum_bounded _ _ _ _ _ hV
    ipra_enter [hi] with [hP, hV, hN, hS, head, clock, phase, hk, lowCoefficients, highCoefficients, poisson]
      using [d, y', subst_data, subst_originalData, subst_poissonRows, subst_unitAmplitudes,
        GaussianEulerLowerPowerCoefficients.subst_source]
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let b := timeIndex zero (sh L) i
    let K := sh P*b
    let s := powerPrecision (sh V) (sh Hpow)
    let u := powerData (sh w) (sh B) b (sh V)
    let power := ap2 powerF (squarePrecision powerF s u) u
    let original := thetaSum f (sh N) (succ (sh prime)) b (sh V) (sh k) (sh p) (sh x) (sh z)
    let reflected := thetaSum g (sh S) (succ (sh prime)) (sh V) K (sh k) (sh q) (sh y) (sh z)
    let C := thetaRadius (sh V)
    have hLo : Δ ⊢[PRAAx] le one (monus (sh L) i) := Common.one_le_monus_of_lt i (sh L) hi
    have hb : Δ ⊢[PRAAx] le one b := le_congr (.eqRefl _) (zero_add _).eqSymm hLo
    have before : Δ ⊢[PRAAx] le b (sh L) := le_congr (zero_add _).eqSymm (.eqRefl _)
      (Common.monus_le_self (sh L) i)
    have tail : Δ ⊢[PRAAx] le (num 16*K) (sh V) :=
      le_trans (mul_le_mul_left (num 16) (mul_le_mul_left (sh P) before)) head
    have bK : Δ ⊢[PRAAx] le b K :=
      le_congr (one_mul b) (.eqRefl K) (mul_le_mul_right b hP)
    have sixteen : Δ ⊢[PRAAx] le one (num 16) := by ipra_le!
    have KBound : Δ ⊢[PRAAx] le K (num 16*K) :=
      le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K sixteen)
    have bV := le_trans bK (le_trans KBound tail)
    have hK : Δ ⊢[PRAAx] le one K := positive_product _ _ hP hb
    have hbSq : Δ ⊢[PRAAx] le one (b*b) := positive_product _ _ hb hb
    have lowCap : Δ ⊢[PRAAx] bounded original C one :=
      bounded_radius_mono _ _ _ _ _ hbSq (le_refl one)
        (mul_le_mul_left C hbSq) (theta_bound f (sh N) (succ (sh prime)) b (sh V) (sh k) (sh p)
          (sh x) (sh z) hN hb hV hk lowCoefficients)
    have highCap := theta_bound g (sh S) (succ (sh prime)) (sh V) K (sh k) (sh q)
      (sh y) (sh z) hS hV hK hk highCoefficients
    have rule : Δ ⊢[PRAAx] poissonRows f g (sh P) (sh V) zero (sh L) (sh N) (sh S) (sh prime)
        (sh k) (sh p) (sh q) (sh x) (sh y) (sh z) (sh V) two := poisson
    have point := rule.allE i
    simp only [Fm.subst_imp, subst_lt, subst_poissonAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at point
    have actual := point.impE hi
    have hFour : Δ ⊢[PRAAx] le one (num 4) := by ipra_pos
    have hD : Δ ⊢[PRAAx] le one (num 4*(sh V*sh V)) := by ipra_pos with [hV]
    have hE : Δ ⊢[PRAAx] le one ((sh V*sh V)*(two*(two*two))) := by ipra_pos with [hV]
    have poissonPay := fraction_order one ((sh V*sh V)*(two*(two*two))) one (num 4*(sh V*sh V)) hE hD (by ipra_le!)
    have source : Δ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source (sh w) (sh R) (sh B) two b (sh V) :=
      .andI phase (.andI (.andI hb hV) bV)
    have squared := cell_squared_bound power original b (sh V) C one s (le_refl one) lowCap
      (original_squared_upper s (sh w) (sh R) (sh B) b (sh V) source)
    have budget := fine_power_clock_paid (Γ := Δ) (sh V) (sh Hpow)
    have room : Δ ⊢[PRAAx] le (num 4*(C*C)) (two*(C*C)*(sh Hpow*sh Hpow)) :=
      le_trans (by ipra_le! : Δ ⊢[PRAAx] le (num 4*(C*C)) (two*(C*C)*(two*two)))
        (mul_le_mul_left (two*(C*C)) (Common.mul_le_mul clock clock))
    have hden : Δ ⊢[PRAAx] le one (one*one*unit s) := by ipra_pos with [unit_positive s]
    have powerPay := fraction_order (C*C) (one*one*unit s) one (num 4) hden hFour
      (le_congr (.eqRefl _) (by ipra_ring) (le_trans room budget))
    have powerCap := transitive squared (add_monotone _ _ _ _ (reflexive (weightedNorm original (sh V) b)) powerPay)
    have cell := original_high_tail_bound (qmul power original) original reflected (sh P) b (sh V)
      (observationError (sh V) two) hP hb hV tail highCap actual poissonPay powerCap
    have norm := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one_right hV (radius_bounded one (sh V) hV) cell)
    exact bound_congr (reversed_original_at f i (sh N) (sh prime) zero (sh V) (sh k) (sh p) (sh x)
      (sh z) (sh Hpow) (sh V) (sh w) (sh B) (sh L) hi).eqSymm (.eqRefl _) (.eqRefl _) norm
  have headPaid : Γ ⊢[PRAAx] le ((L*P)*num 16) (one*V) :=
    le_congr (by ipra_ring) (one_mul V).eqSymm head
  have final := bounded_radius_mono _ _ _ _ _ hV (by ipra_pos) headPaid total
  exact bound_congr (sum_reverse (originalBody f) L d) (.eqRefl _) (.eqRefl _) final

#print axioms high_tail_fold_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHighTailFold
