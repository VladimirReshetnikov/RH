import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPlaceWeights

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
  have aLarge : Δ ⊢[PRAAx] le (num 500) a :=
    le_trans (le_of_eq_add (d := num 62001) (by ipra_ring)) ha
  have aSquare : Δ ⊢[PRAAx] le (num 250000) (pw a two) :=
    le_congr (pw_numeral 500 2) (.eqRefl _) (pw_le_pw two aLarge)
  have jLarge : Δ ⊢[PRAAx] le (num 250000) j := le_trans aSquare
    (le_trans (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N)))
  have million : Δ ⊢[PRAAx] le (num 1000000) (num 4*j) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) jLarge)
  have e₁ : Δ ⊢[PRAAx] le (j*num 1000000) (num 4*pw j two) :=
    le_congr (.eqRefl _) ((by ipra_ring : Δ ⊢[PRAAx] j*(num 4*j) ≐ num 4*(j*j)).eqTrans
      (congrMul (.eqRefl _) (Common.pw_two j).eqSymm)) (mul_le_mul_left j million)
  have e₂ : Δ ⊢[PRAAx] le (num 4*pw j two) (baseExponent N) :=
    mul_le_mul_left (num 4) (pw_le_pw_exp (Common.one_le_succ (blog N))
      (le_of_eq_add (d := num 4) (by ipra_ring)))
  have cut := pw_le_pw (num 1000000) (le_of_lt (lt_blog_all (Γ := Δ) N))
  exact le_trans (le_congr (.eqRefl _) (pw_pow two j (num 1000000)) cut)
    (le_trans (pw_le_pw_exp Common.one_le_two (le_trans e₁ e₂))
      (weight_base_window q N hq hN conductorSize).andE₂.andE₁)

/-- The original hundredth-power log condition, on the common harmonic denominator. -/
theorem weight_log_power (a n B F : PTm v)
    (hScale : Δ ⊢[PRAAx] le (pw a (num 2500)) n)
    (hLog : Δ ⊢[PRAAx] le B (pw a (num 25)*F)) :
    Δ ⊢[PRAAx] le (pw B (num 100)) (n*pw F (num 100)) := by
  have read : Δ ⊢[PRAAx] pw (pw a (num 25)*F) (num 100) ≐ pw a (num 2500)*pw F (num 100) :=
    (pw_mul_bases (pw a (num 25)) F (num 100)).eqTrans
      (congrMul ((pw_pow a (num 25) (num 100)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))) (.eqRefl _))
  exact le_trans (le_congr (.eqRefl _) read (pw_le_pw (num 100) hLog))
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
  have guards := cofinal_guards s n t large
  have scaleRoom := guards.andE₂.andE₂.andE₂.andE₂.andE₂
  have ha4 : Γ ⊢[PRAAx] le (num 4) a := le_trans (le_of_eq_add (d := num 62497) (by ipra_ring)) scaleRoom.andE₁
  have ha := le_trans (Common.one_le_succ (num 3)) ha4
  have hn := le_trans (pw_one_le ha k) guards.andE₁.andE₁
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces guards.andE₂.andE₂.andE₂.andE₁
  have window := paired_integer_window config u c srcF srcG guards.andE₂.andE₁ hu place
  have far := window.andE₁.andE₁
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le Common.one_le_two _) far
  have payment : Γ ⊢[PRAAx] le (succ k*num 1000000) a :=
    le_congr (mul_comm (num 1000000) (succ k)) (.eqRefl _) scaleRoom.andE₂
  have nearFar := near_power_le_far a n N (succ k) (num 1000000)
    (le_of_lt guards.andE₁.andE₂) payment far
  have hq := selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces
  have farBase := far_power_le_base a q N scaleRoom.andE₁ hq.andE₁ hN hq.andE₂ far
  have fiveEight : Γ ⊢[PRAAx] le (num 5) (num 8) := le_of_eq_add (d := num 3) (by ipra_ring)
  have cube : Γ ⊢[PRAAx] le (num 3) (pw a two) := le_trans (le_succ_self (num 3))
    (le_trans ha4 (le_base_pw Common.one_le_two))
  have fiveN : Γ ⊢[PRAAx] le (num 5) N := le_trans (le_congr (.eqRefl _) (pw_numeral 2 3).eqSymm fiveEight)
    (le_trans (pw_le_pw_exp Common.one_le_two cube) far)
  have fiveB : Γ ⊢[PRAAx] le (num 5) b :=
    le_trans fiveN (le_trans (le_base_pw (Common.one_le_succ (num 999999))) farBase)
  have base := selected_weight_base s n t u c a₀ M q srcF srcG large hu smallScale smallPlaces hM hq.andE₁ hq.andE₂
  exact .andI hn (.andI nearFar (.andI farBase (.andI fiveB (.andI base.andE₁
    (weight_log_power a n (logNumerator M q N) (logDenominator M N)
      guards.andE₂.andE₂.andE₂.andE₂.andE₁ base.andE₂.andE₂.andE₂.andE₂.andE₂)))))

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
  have scales := selected_scale_separation s n t u c a₀ one srcF srcG large hu smallScale smallPlaces (le_refl one)
  have hq := (selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces).andE₁
  have hN := le_trans (le_base_pw (Common.one_le_succ (num 999999))) scales.andE₂.andE₁
  have hb := le_trans (Common.one_le_succ (num 4)) scales.andE₂.andE₂.andE₂.andE₁
  exact place_weight_bounds member q n N b hq scales.andE₁ hN hb scales.andE₂.andE₂.andE₂.andE₂.andE₁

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
