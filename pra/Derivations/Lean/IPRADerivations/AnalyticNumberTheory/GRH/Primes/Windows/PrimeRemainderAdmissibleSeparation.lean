import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalWeightBase
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PrimeRemainderPlaceWeights
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! The actual selected integer cutoffs and weight base satisfy the
separation powers used by the original terminal construction. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleSeparation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog le_of_pw_two_lt_succ lt_blog_all)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weightBase weight_base_window)

open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleRanks (nearRank place_ratio_payment)
open PrimeRemainderAdmissibleScale (near_power_le_far)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator near_bound_at_weight_base selected_weight_base)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderPlaceWeights (placeCutoff placeWeight place_weight_bounds)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {v : ℕ} {Δ : List (Fm PTm v)}

/-- The selected base is above the millionth power of the far cutoff. -/
theorem far_power_le_base (a q N : PTm v)
    (ha : Δ ⊢[PRAAx] le (num 62501) a) (hq : Δ ⊢[PRAAx] le one q) (hN : Δ ⊢[PRAAx] le one N)
    (conductorSize : Δ ⊢[PRAAx] le q N) (far : Δ ⊢[PRAAx] le (pw two (pw a two)) N) :
    Δ ⊢[PRAAx] le (pw N (num 1000000)) (weightBase q N) := by
  let j := cutoffExponent N
  have aSquare : Δ ⊢[PRAAx] le (num 250000) (pw a two) :=
    le_congr (pw_numeral 500 2) (.eqRefl _) (pw_le_pw two (by ipra_le! : Δ ⊢[PRAAx] le (num 500) a))
  have jLarge : Δ ⊢[PRAAx] le (num 250000) j := le_trans aSquare
    (le_trans (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N)))
  have e₁ : Δ ⊢[PRAAx] le (j*num 1000000) (num 4*pw j two) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (Common.pw_two j).eqSymm)
      (by ipra_le! with [mul_le_mul_left j jLarge])
  have e₂ : Δ ⊢[PRAAx] le (num 4*pw j two) (baseExponent N) :=
    mul_le_mul_left (num 4) (pw_le_pw_exp (Common.one_le_succ (blog N)) (by ipra_le!))
  have cut := pw_le_pw (num 1000000) (le_of_lt (lt_blog_all (Γ := Δ) N))
  exact le_trans (le_congr (.eqRefl _) (pw_pow two j (num 1000000)) cut)
    (le_trans (pw_le_pw_exp Common.one_le_two (le_trans e₁ e₂))
      (weight_base_window q N hq hN conductorSize).andE₂.andE₁)

/-- The original hundredth-power log condition, on the common harmonic denominator. -/
theorem weight_log_power (a n B F : PTm v)
    (hScale : Δ ⊢[PRAAx] le (pw a (num 2500)) n)
    (hLog : Δ ⊢[PRAAx] le B (pw a (num 25)*F)) :
    Δ ⊢[PRAAx] le (pw B (num 100)) (n*pw F (num 100)) := by
  exact le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (num 100) hLog))
    (mul_le_mul_right (pw F (num 100)) hScale)

variable {Γ : List (Fm PTm 1)}

/-- Both original scale separations and the logarithm bound hold at
one cofinal cutoff with the same computed weight base. -/
theorem selected_scale_separation (s : Inputs) (n t u c a₀ M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (hM : Γ ⊢[PRAAx] le one M) :
    let N := selectedCutoff (atNear s n t) u c
    let q := conductor s.leftModulus n
    let b := weightBase q N
    Γ ⊢[PRAAx] le one n ⋏ le (pw n (num 1000000)) N ⋏ le (pw N (num 1000000)) b ⋏
      le (num 5) b ⋏ dvd (q*N) b ⋏ le (pw (logNumerator M q N) (num 100)) (n*pw (logDenominator M N) (num 100)) := by
  intro N q b
  let config := atNear s n t
  let a := config.geometry.scale
  let k := nearExponent t
  ipra_rcases cofinal_guards s n t large as ⟨⟨hlow, hlt⟩, hpair, _, hmod, hscale, ha62, hpay⟩
  have ha : Γ ⊢[PRAAx] le one a := by ipra_le!
  have hn := le_trans (pw_one_le ha k) hlow
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces hmod
  have far := (paired_integer_window config u c srcF srcG hpair hu place).andE₁.andE₁
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le Common.one_le_two _) far
  have nearFar := near_power_le_far a n N (succ k) (num 1000000) (le_of_lt hlt) (by ipra_le!) far
  ipra_rcases selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces as ⟨hq₁, hqN⟩
  have farBase := far_power_le_base a q N ha62 hq₁ hN hqN far
  have cube : Γ ⊢[PRAAx] le (num 3) (pw a two) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 3) a) (le_base_pw Common.one_le_two)
  have fiveN : Γ ⊢[PRAAx] le (num 5) N :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 3).eqSymm (by ipra_le! : Γ ⊢[PRAAx] le (num 5) (num 8)))
      (le_trans (pw_le_pw_exp Common.one_le_two cube) far)
  have fiveB : Γ ⊢[PRAAx] le (num 5) b := le_trans fiveN (le_trans (le_base_pw (by ipra_pos)) farBase)
  ipra_rcases selected_weight_base s n t u c a₀ M q srcF srcG large hu smallScale smallPlaces hM hq₁ hqN as
    ⟨hdvd, _, _, _, _, hlog⟩
  exact .andI hn (.andI nearFar (.andI farBase (.andI fiveB (.andI hdvd
    (weight_log_power a n (logNumerator M q N) (logDenominator M N) hscale hlog)))))

/-- The original place weight at the actual selected integer cutoffs,
with the exact long-order identity and conductor divisibility. -/
theorem selected_place_weight (s : Inputs) (n t u c a₀ member : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6))) :
    let N := selectedCutoff (atNear s n t) u c
    let q := conductor s.leftModulus n
    let b := weightBase q N
    let w := placeWeight member n N b
    let C := placeCutoff member n N
    Γ ⊢[PRAAx] dvd q w ⋏ le one w ⋏ le w b ⋏ C*w ≐ n*b := by
  intro N q b w C
  ipra_rcases selected_scale_separation s n t u c a₀ one srcF srcG large hu smallScale smallPlaces (le_refl one) as
    ⟨hn, hnear, _, h5b, hdvd, _⟩
  have hq := (selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces).andE₁
  exact place_weight_bounds member q n N b hq hn (le_trans (le_base_pw (by ipra_pos)) hnear) (by ipra_le!) hdvd

/-- The cofinal power estimate with the original weight base in its
rank fraction and the arithmetic logarithm of that same base. -/
theorem near_bound_at_original_scales (s : Inputs)
    (n t u c a₀ M familyRank dim height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one familyRank)
    (hrv : Γ ⊢[PRAAx] le familyRank dim)
    (terminal : let config := atNear s n t
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] terminalComparisons config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)
        familyRank dim (weightBase q N) height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  let N := selectedCutoff config u c
  let b := weightBase (conductor s.leftModulus n) N
  have scales := selected_scale_separation s n t u c a₀ M srcF srcG large hu smallScale smallPlaces hM
  exact near_bound_at_weight_base s n t u c a₀ M familyRank dim b height vp vm gp gm eu el
    srcF srcG large hu smallScale smallPlaces hM hr hrv scales.andE₂.andE₂.andE₂.andE₁ terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleSeparation
