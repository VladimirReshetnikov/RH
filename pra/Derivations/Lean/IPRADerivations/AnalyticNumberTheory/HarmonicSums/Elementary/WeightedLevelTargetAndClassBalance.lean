import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PrimeRemainderPlaceWeights
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicLogFactorial
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicPowerPair
import IPRADerivations.Foundations.PowerTactics

/-! # Weighted harmonic-mean level targets, upper-window readback, and class-one balance

Extracts and generalizes `FinalLevelLogTarget`, `FinalLevelTargetPower`,
`TerminalRateUpperReadback`, `TerminalRateDiagramMean.{defect, absorb}`,
`TerminalRateClassChange.{slack, marked, difference}`, and
`TerminalRateLevelSlack.bound` to arbitrary arity `n` strictly outside `GRH/`
with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic
  (harmonicLogNumerator harmonic_log_numerator_mono harmonic_log_numerator_mul_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights (offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Weighted harmonic-mean target and rank-scale bounds
-- ============================================================================

/-- Numerator of the average weight logarithm at denominator `f * F`. -/
def meanNumerator (u f M F x N b : PTm n) : PTm n :=
  u * harmonicLogNumerator M b F + monus f u * harmonicLogNumerator M (offWeight x N b) F

private theorem harmonic_log_le (M F w b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le w b) :
    Γ ⊢[PRAAx] le (harmonicLogNumerator M w F) (harmonicLogNumerator M b F) := by
  have hBase : Γ ⊢[PRAAx] le (S M F) (S (M * b) F) :=
    S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hb))
  exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (eq_add_of_le hBase) (S_mono F (mul_le_mul_left M h)))

theorem mean_numerator_le (u f M F x N b : PTm n)
    (marked : Γ ⊢[PRAAx] le u f) (hb : Γ ⊢[PRAAx] le one b)
    (wLe : Γ ⊢[PRAAx] le (offWeight x N b) b) :
    Γ ⊢[PRAAx] le (meanNumerator u f M F x N b) (f * harmonicLogNumerator M b F) := by
  let L := harmonicLogNumerator M b F
  have add := mul_le_mul_left (monus f u) (harmonic_log_le M F (offWeight x N b) b hb wLe)
  have split : Γ ⊢[PRAAx] u * L + monus f u * L ≐ f * L :=
    (by ipra_ring : Γ ⊢[PRAAx] u * L + monus f u * L ≐ (u + monus f u) * L).eqTrans
      (congrMul (eq_add_of_le marked).eqSymm (.eqRefl L))
  exact le_congr (.eqRefl _) split (add_le_add_left (u * L) add)

/-- Cleared numerator of the final-level target at common denominator `2 * f * F`. -/
def targetNumerator (m f L_log A C : PTm n) : ZT n :=
  ⟨two * (m * A + f * pred m * C), num 15 * f * L_log⟩

theorem rank_scale_lower (m : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] le (two * m + num 15) (num 38 * pred m) := by
  let k := pred m
  have split : Γ ⊢[PRAAx] m ≐ succ k := Common.pos_of_two_le hm
  have hk : Γ ⊢[PRAAx] le one k := Order.le_of_lt_succ (le_congr (.eqRefl _) split hm)
  have h1 : Γ ⊢[PRAAx] two * m + num 15 ≐ two * k + num 17 := by
    ipra_rw [split]; ipra_ring
  exact le_congr h1.eqSymm (.eqRefl _) (by ipra_le [k] 36 * sl hk + 19)

theorem target_range (m f L_log A C : PTm n)
    (hm : Γ ⊢[PRAAx] le two m)
    (mean : Γ ⊢[PRAAx] le A (f * L_log))
    (scaledLo : Γ ⊢[PRAAx] le (num 19 * L_log) C)
    (scaledHi : Γ ⊢[PRAAx] le C (num 23 * L_log)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * f * (m * L_log))) (targetNumerator m f L_log A C) ⋏
      zle (targetNumerator m f L_log A C) (ZT.ofNat (two * f * (num 24 * m * L_log))) := by
  let k := pred m
  have split : Γ ⊢[PRAAx] m ≐ succ k := Common.pos_of_two_le hm
  have kLe : Γ ⊢[PRAAx] le k m := le_of_lt (Common.pred_lt split)
  have lowScalar := rank_scale_lower m hm
  have low : Γ ⊢[PRAAx] le (two * f * (m * L_log) + num 15 * f * L_log) (two * (m * A + f * k * C)) := by
    have step : Γ ⊢[PRAAx] le (two * f * (m * L_log) + num 15 * f * L_log) (two * (f * k * (num 19 * L_log))) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (f * L_log) lowScalar)
    exact le_trans (le_trans step (mul_le_mul_left two (mul_le_mul_left (f * k) scaledLo)))
      (mul_le_mul_left two (le_add_left _ _))
  have upper : Γ ⊢[PRAAx] le (two * (m * A + f * k * C)) (two * f * (num 24 * m * L_log)) := by
    have product := Common.mul_le_mul (mul_le_mul_left f kLe) scaledHi
    exact le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (add_le_add₂ (mul_le_mul_left m mean) product))
  exact .andI (le_congr (.eqRefl _) (add_zero _).eqSymm low)
    (le_congr (add_zero _).eqSymm (.eqRefl _) (le_trans upper (le_add_right _ _)))

-- ============================================================================
-- Section 2: Powered level-target bounds and upper-window readback
-- ============================================================================

def levelPower (f : PTm n) : PTm n := two * f

def scaledExponent (m f : PTm n) : PTm n := levelPower f * pred m

def weightedNumerator (m f u b w X : PTm n) : PTm n :=
  (pw b (two * (m * u)) * pw w (two * (m * monus f u))) * X

def weightedDenominator (f b Y : PTm n) : PTm n := pw b (num 15 * f) * Y

def targetPowerNumerator (m f u b w X : PTm n) : PTm n :=
  weightedNumerator m f u b w (pw X (scaledExponent m f))

def targetPowerDenominator (m f b Y : PTm n) : PTm n :=
  weightedDenominator f b (pw Y (scaledExponent m f))

theorem weighted_power_bounds (m f u b w X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hB : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one w)
    (wCap : Γ ⊢[PRAAx] le w b) (uCap : Γ ⊢[PRAAx] le u f)
    (Xlo : Γ ⊢[PRAAx] le (pw b (num 19 * scaledExponent m f) * Y) X)
    (Xhi : Γ ⊢[PRAAx] le X (pw b (num 23 * scaledExponent m f) * Y)) :
    let U := weightedNumerator m f u b w X
    let V := weightedDenominator f b Y
    Γ ⊢[PRAAx] le (V * pw (pw b m) (levelPower f)) U ⋏
      le U (V * pw (pw b (num 24 * m)) (levelPower f)) := by
  intro U V
  let E := levelPower f
  let K := scaledExponent m f
  let A := two * (m * u)
  let B := two * (m * monus f u)
  let C := num 15 * f
  have lowExp : Γ ⊢[PRAAx] le (m * E + C) (num 19 * K) := by
    have h := mul_le_mul_right f (rank_scale_lower m hm)
    ipra_le [E, C, K, scaledExponent, levelPower] sl h
  have left : Γ ⊢[PRAAx] V * pw (pw b m) E ≐ pw b (m * E + C) * Y := by
    dsimp only [V, weightedDenominator, C]
    ipra_pow_eq
  have weightPos : Γ ⊢[PRAAx] le one (pw b A * pw w B) :=
    Common.one_le_mul _ _ (pw_one_le hB A) (pw_one_le hW B)
  have low : Γ ⊢[PRAAx] le (V * pw (pw b m) E) U := by
    have h1 := mul_le_mul_right Y (pw_le_pw_exp hB lowExp)
    have h2 := mul_le_mul_right X weightPos
    exact le_trans (le_congr left.eqSymm (.eqRefl _) h1)
      (le_trans Xlo (le_congr (one_mul X) (.eqRefl _) h2))
  have weightExp : Γ ⊢[PRAAx] A + B ≐ m * E := by
    have h := congrMul (.eqRefl (two * m)) (eq_add_of_le uCap)
    ipra_lc [A, B, E, levelPower] -natEq h
  have weightBound : Γ ⊢[PRAAx] le (pw b A * pw w B) (pw b (m * E)) :=
    le_congr (.eqRefl _) (by ipra_rw [← weightExp]; ipra_pow_eq)
      (mul_le_mul_left (pw b A) (pw_le_pw B wCap))
  have upperExp : Γ ⊢[PRAAx] le (m * E + num 23 * K) ((num 24 * m) * E) := by
    have h := mul_le_mul_left (num 23 * E) (le_of_lt (Common.pred_lt (Common.pos_of_two_le hm)))
    ipra_le [K, scaledExponent] sl h
  have midpoint : Γ ⊢[PRAAx] le U (pw b (m * E + num 23 * K) * Y) :=
    le_congr (.eqRefl U) (by ipra_pow_eq) (Common.mul_le_mul weightBound Xhi)
  have highRead : Γ ⊢[PRAAx] pw b C * (pw b ((num 24 * m) * E) * Y) ≐ V * pw (pw b (num 24 * m)) E := by
    dsimp only [V, weightedDenominator, C]
    ipra_pow_eq
  have high : Γ ⊢[PRAAx] le U (V * pw (pw b (num 24 * m)) E) :=
    le_trans midpoint (le_trans (mul_le_mul_right Y (pw_le_pw_exp hB upperExp))
      (le_congr (one_mul _) highRead
        (mul_le_mul_right (pw b ((num 24 * m) * E) * Y) (pw_one_le hB C))))
  exact .andI low high

theorem target_power_bounds (m f u b w X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hB : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one w)
    (wCap : Γ ⊢[PRAAx] le w b) (uCap : Γ ⊢[PRAAx] le u f)
    (Xlo : Γ ⊢[PRAAx] le (pw b (num 19) * Y) X)
    (Xhi : Γ ⊢[PRAAx] le X (pw b (num 23) * Y)) :
    let U := targetPowerNumerator m f u b w X
    let V := targetPowerDenominator m f b Y
    Γ ⊢[PRAAx] le (V * pw (pw b m) (levelPower f)) U ⋏
      le U (V * pw (pw b (num 24 * m)) (levelPower f)) := by
  let K := scaledExponent m f
  have read (j : PTm n) : Γ ⊢[PRAAx] pw (pw b j * Y) K ≐ pw b (j * K) * pw Y K := by ipra_pow_eq
  exact weighted_power_bounds m f u b w (pw X K) (pw Y K) hm hB hW wCap uCap
    (le_congr (read (num 19)) (.eqRefl _) (pw_le_pw K Xlo))
    (le_congr (.eqRefl _) (read (num 23)) (pw_le_pw K Xhi))

private theorem remove_width (f b R U Y p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (width : Γ ⊢[PRAAx] le R b)
    (window : Γ ⊢[PRAAx] le (weightedDenominator f b Y * pw p (levelPower f))
      (U * pw R (levelPower f))) :
    Γ ⊢[PRAAx] le (Y * pw p (levelPower f)) U := by
  let E := levelPower f
  have smaller := pw_le_pw_exp hb (show Γ ⊢[PRAAx] le E (num 15 * f) by
    ipra_le [E, levelPower] 13 * 𝔞 f)
  apply Common.mul_cancel_le (pw_one_le hb E)
  have h := mul_le_mul_right (Y * pw p E) smaller
  have top := mul_le_mul_left U (pw_le_pw E width)
  exact le_trans (le_congr (by ipra_ring) (by unfold weightedDenominator E; ipra_ring) h)
    (le_trans window (le_congr (.eqRefl _) (mul_comm _ _) top))

private theorem readback_precision (m f u M : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hu : Γ ⊢[PRAAx] le u f)
    (clock : Γ ⊢[PRAAx] le (scaledExponent m f + levelPower f + two) M) :
    let E := levelPower f
    let K := scaledExponent m f
    Γ ⊢[PRAAx] le (two * (m * u) + two * (m * monus f u) + K + pred m + num 3 + m * E) (num 4 * M) := by
  intro E K
  have small : Γ ⊢[PRAAx] le (pred m) K :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pred m) (Common.one_le_mul _ _ Common.one_le_two hf))
  have full : Γ ⊢[PRAAx] m * E ≐ K + E :=
    (congrMul (Common.pos_of_one_le hm) (.eqRefl E)).eqTrans (by unfold K E scaledExponent; ipra_ring)
  have split : Γ ⊢[PRAAx] m * E ≐ two * (m * u) + two * (m * monus f u) :=
    (by unfold E levelPower; ipra_ring : Γ ⊢[PRAAx] m * E ≐ two * m * f).eqTrans
      ((congrMul (.eqRefl (two * m)) (eq_add_of_le hu)).eqTrans (by ipra_ring))
  have hclock : Γ ⊢[PRAAx] le (K + E + two) M := clock
  have h1 : Γ ⊢[PRAAx] two * (m * u) + two * (m * monus f u) + K + pred m + num 3 + m * E ≐
      num 3 * K + two * E + pred m + num 3 := by
    ipra_rw [← split, full]; ipra_ring
  exact le_congr h1.eqSymm (.eqRefl _) (by ipra_le sl small + 4 * sl hclock + 2 * 𝔞 E + 5)

/-- Extract `TerminalRateUpperReadback.upper` at arbitrary arity `n`. -/
theorem upper_window_readback (m f u b w I D P T p R M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hu : Γ ⊢[PRAAx] le u f)
    (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w)
    (hI : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le one P) (hT : Γ ⊢[PRAAx] le one T) (hp : Γ ⊢[PRAAx] le one p)
    (ratio : Γ ⊢[PRAAx] le P (I * T)) (width : Γ ⊢[PRAAx] le R b)
    (clock : Γ ⊢[PRAAx] le (scaledExponent m f + levelPower f + two) M)
    (factorPaid : Γ ⊢[PRAAx] le (M * (I * T)) L)
    (paid : Γ ⊢[PRAAx] le (M * weightedNumerator m f u b w
      (pw (I * T) (scaledExponent m f) * pw D (pred m))) L)
    (window : Γ ⊢[PRAAx] le (weightedDenominator f b (pw P (scaledExponent m f)) * pw p (levelPower f))
      (weightedNumerator m f u b w (pw (I * T) (scaledExponent m f) * pw D (pred m)) * pw R (levelPower f))) :
    let F := fact L
    let E := levelPower f
    let W := u * harmonicLogNumerator M b F + monus f u * harmonicLogNumerator M w F
    let C := E * (harmonicLogNumerator M I F + harmonicLogNumerator M T F) + harmonicLogNumerator M D F
    let G := E * harmonicLogNumerator M P F
    Γ ⊢[PRAAx] le (E * harmonicLogNumerator M p F + m * G) (two * m * W + m * C + num 4 * F) := by
  intro F E W C G
  have hM := le_trans Common.one_le_two (le_trans (le_add_left _ _) clock)
  have hIT := Common.one_le_mul _ _ hI hT
  have range := remove_width f b R _ _ p hb width window
  have comparison := HarmonicPowerPair.compare hM hP hp hb hw hIT hD range paid
  have atP : Γ ⊢[PRAAx] le (harmonicLogNumerator M P F) (harmonicLogNumerator M (I * T) F) :=
    harmonic_log_numerator_mono ratio
  have high := (harmonic_log_numerator_mul_bounds hM hI hT factorPaid).andE₂
  have reserve := le_trans (mul_le_mul_right (quo F M) (readback_precision m f u M hm hf hu clock))
    (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 4) (Division.mul_quo_le (Common.pos_of_one_le hM))))
  have split (z : PTm n) := congrMul (congrMul (Common.pos_of_one_le hm) (.eqRefl E)) (.eqRefl z)
  have extra := mul_le_mul_right (harmonicLogNumerator M D F)
    (le_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm (le_succ_self _))
  have Ilog := split (harmonicLogNumerator M (I * T) F)
  have Plog := split (harmonicLogNumerator M P F)
  dsimp only [W, C, G, E, scaledExponent, F] at comparison atP high reserve extra Ilog Plog ⊢
  ipra_le sl comparison + 𝔞 (levelPower f) * sl atP + 𝔞 (m * levelPower f) * sl high +
    sl reserve + sl extra with natEq Ilog - natEq Plog

-- ============================================================================
-- Section 3: Harmonic-mean defect, level-slack bound, and class-one balance
-- ============================================================================

def meanDefect (f u W X T Y : PTm n) : PTm n := monus (f * Y + u * T) (W + u * X + f * T)

theorem absorb_meanDefect (f u W X T Y m a c M F P O : PTm n)
    (mean : Γ ⊢[PRAAx] le (W + u * X + f * T) (f * Y + u * T) ⋏
      le (f * Y + u * T) (W + u * X + f * T + f * quo F M))
    (mesh : Γ ⊢[PRAAx] le a M) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le c f)
    (prime : Γ ⊢[PRAAx] le F P) (budget : Γ ⊢[PRAAx] le (f * m * P) O) :
    Γ ⊢[PRAAx] (W + u * X + f * T + meanDefect f u W X T Y ≐ f * Y + u * T) ⋏
      le (meanDefect f u W X T Y) (f * quo F M) ⋏
      le (two * c * m * a * meanDefect f u W X T Y) (levelPower f * O) := by
  have eq := eq_add_of_le mean.andE₁
  have bound : Γ ⊢[PRAAx] le (meanDefect f u W X T Y) (f * quo F M) := by
    ipra_le [meanDefect] sl mean.andE₂ with -natEq eq
  have step := le_trans (mul_le_mul_right (quo F M) mesh)
    (Division.mul_quo_le (Common.pos_of_one_le hM))
  have paid : Γ ⊢[PRAAx] le (c * m * (a * quo F M)) O :=
    le_trans (Common.mul_le_mul (mul_le_mul_right m hc) (le_trans step prime)) budget
  have abs : Γ ⊢[PRAAx] le (two * c * m * a * meanDefect f u W X T Y) (levelPower f * O) := by
    ipra_le [levelPower] 𝔞 (two * c * m * a) * sl bound + 𝔞 (two * f) * sl paid
  exact .andI eq.eqSymm (.andI bound abs)

def levelSlackTerm (f m a E Y W cp cn A P H : PTm n) : PTm n :=
  monus (f * E * m * a * (Y + cp) + f * a * E * P + num 32 * (f * E * a) * A)
    (f * m * H + E * m * a * W + f * E * m * a * cn)

theorem marked_level_slack_eq (f m a E Y W cp cn A P F V C G J : PTm n)
    (period : Γ ⊢[PRAAx] E * cn + G + V ≐ E * (F + cp) + C)
    (level : Γ ⊢[PRAAx] le (f * E * m * (J + a * F) + E * m * a * W + f * a * m * C)
      (f * E * m * a * Y + f * a * E * P + f * a * m * G + num 32 * (f * E * a) * A)) :
    let H := E * J + a * V
    Γ ⊢[PRAAx] f * m * H + E * m * a * W + f * E * m * a * cn +
        levelSlackTerm f m a E Y W cp cn A P H ≐
      f * E * m * a * (Y + cp) + f * a * E * P + num 32 * (f * E * a) * A := by
  intro H
  have h := congrMul (Prf.eqRefl (Γ := Γ) (f * m * a)) period
  exact (eq_add_of_le (by ipra_le [H] sl level with natEq h)).eqSymm

theorem class_gain_marked_difference (q c f x b N B S E m H P A u X Y W cp cn y t d R gp gn : PTm n)
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (mean : Γ ⊢[PRAAx] W + u * y + f * t + d ≐ f * Y + u * t)
    (marked : let a := x * b
      Γ ⊢[PRAAx] f * m * H + E * m * a * W + f * E * m * a * cn + R ≐
        f * E * m * a * (Y + cp) + f * a * E * P + num 32 * (f * E * a) * A)
    (gain : let h := x * B * (N * S)
      Γ ⊢[PRAAx] q * (N * B) * X + b * (gn + h * (u * t + c * q * cn)) ≐
        b * (gp + h * (u * y + c * q * (t + cp)))) :
    let Z := N * B
    let a := x * b
    Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R + E * m * b * gp ≐
      q * Z * (S * c * E * a * P + E * m * X) + E * m * b * gn +
        E * S * a * Z * (m * d + num 32 * f * A) := by
  dsimp only at marked gain ⊢
  ipra_rw [count] at marked
  ipra_rw [count] at mean
  ipra_rw [count]
  ipra_lc 𝔞 (S * (N * B)) * natEq marked - 𝔞 (E * m) * natEq gain -
    𝔞 (E * m * (x * b) * S * (N * B)) * natEq mean

theorem levelSlackTerm_upper (f m a Y W cp cn A P F V C G J : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (period : Γ ⊢[PRAAx] (two * f) * cn + G + V ≐ two * f * (F + cp) + C)
    (jet : Γ ⊢[PRAAx] le (a * Y) (J + a * F))
    (placement : Γ ⊢[PRAAx] le (two * f * P + m * G) (two * m * W + m * C + num 4 * F)) :
    let E := two * f
    let H := E * J + a * V
    Γ ⊢[PRAAx] le (levelSlackTerm f m a E Y W cp cn A P H) (f * E * a * (num 4 * F + num 32 * A)) := by
  intro E H
  apply Order.monus_le_of_le_add
  have err := mul_le_mul_left (f * a * num 4 * F) (Common.one_le_mul _ _ Common.one_le_two hf)
  have eq := congrMul (Prf.eqRefl (Γ := Γ) (f * m * a)) period
  ipra_le [E, H] sl err + 𝔞 (f * E * m) * sl jet + 𝔞 (f * a) * sl placement with -natEq eq

/-- Combine `marked_level_slack_eq`, `class_gain_marked_difference`, and
`levelSlackTerm_upper` to prove both the exact `balance` equation and the
`room` upper bound on `levelSlackTerm` simultaneously. -/
theorem class_balance_and_slack_room
    (q c f x b N B_fac S m P A u X Y W cp cn y t V C G J gp gn F : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (mean_lo : Γ ⊢[PRAAx] le (W + u * y + f * t) (f * Y + u * t))
    (period : Γ ⊢[PRAAx] (two * f) * cn + G + V ≐ (two * f) * (F + cp) + C)
    (level :
      let E := two * f
      let a := x * b
      Γ ⊢[PRAAx] le (f * E * m * (J + a * F) + E * m * a * W + f * a * m * C)
        (f * E * m * a * Y + f * a * E * P + f * a * m * G + num 32 * (f * E * a) * A))
    (jet : Γ ⊢[PRAAx] le ((x * b) * Y) (J + (x * b) * F))
    (placement : Γ ⊢[PRAAx] le (two * f * P + m * G) (two * m * W + m * C + num 4 * F))
    (gain : let h := x * B_fac * (N * S)
      Γ ⊢[PRAAx] q * (N * B_fac) * X + b * (gn + h * (u * t + c * q * cn)) ≐
        b * (gp + h * (u * y + c * q * (t + cp)))) :
    let E := two * f
    let a := x * b
    let Z := N * B_fac
    let H := E * J + a * V
    let d := meanDefect f u W y t Y
    let R := levelSlackTerm f m a E Y W cp cn A P H
    Γ ⊢[PRAAx]
      (q * Z * (S * c * m * H) + S * Z * R + E * m * b * gp ≐
        q * Z * (S * c * E * a * P + E * m * X) + E * m * b * gn +
          E * S * a * Z * (m * d + num 32 * f * A)) ⋏
      le R (f * E * a * (num 4 * F + num 32 * A)) := by
  intro E a Z H d R
  have hmean : Γ ⊢[PRAAx] W + u * y + f * t + d ≐ f * Y + u * t := (eq_add_of_le mean_lo).eqSymm
  have hmarked := marked_level_slack_eq f m a E Y W cp cn A P F V C G J period level
  have hbal := class_gain_marked_difference q c f x b N B_fac S E m H P A u X Y W cp cn y t d R gp gn
    count hmean hmarked gain
  have hroom := levelSlackTerm_upper f m a Y W cp cn A P F V C G J hf period jet placement
  exact .andI hbal hroom

#print axioms mean_numerator_le
#print axioms rank_scale_lower
#print axioms target_range
#print axioms weighted_power_bounds
#print axioms target_power_bounds
#print axioms upper_window_readback
#print axioms absorb_meanDefect
#print axioms marked_level_slack_eq
#print axioms class_gain_marked_difference
#print axioms levelSlackTerm_upper
#print axioms class_balance_and_slack_room

end LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance
