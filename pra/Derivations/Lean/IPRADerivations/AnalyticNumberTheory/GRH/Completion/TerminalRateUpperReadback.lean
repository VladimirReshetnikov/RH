import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback

/-! # Reading the upper end of the selected prime window

The denominator of the level target contains fifteen powers of the
base per place. Two of those powers already contain the window width.
Cancelling them before passing to logarithms keeps the original horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUpperReadback

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelTargetPower (levelPower scaledExponent weightedNumerator weightedDenominator)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem remove_width (f b R U Y p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (width : Γ ⊢[PRAAx] le R b)
    (window : Γ ⊢[PRAAx] le (weightedDenominator f b Y*pw p (levelPower f))
      (U*pw R (levelPower f))) :
    Γ ⊢[PRAAx] le (Y*pw p (levelPower f)) U := by
  let E := levelPower f
  have smaller := pw_le_pw_exp hb (show Γ ⊢[PRAAx] le E (num 15*f) by
    ipra_le! using [E,levelPower])
  apply Common.mul_cancel_le (pw_one_le hb E)
  have h := mul_le_mul_right (Y*pw p E) smaller
  have top := mul_le_mul_left U (pw_le_pw E width)
  ipra_le! with [h,window,top] using [weightedDenominator,E]

private theorem precision (m f u M : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hu : Γ ⊢[PRAAx] le u f)
    (clock : Γ ⊢[PRAAx] le (scaledExponent m f+levelPower f+two) M) :
    let E := levelPower f
    let K := scaledExponent m f
    Γ ⊢[PRAAx] le (two*(m*u)+two*(m*monus f u)+K+pred m+num 3+m*E) (num 4*M) := by
  intro E K
  have small : Γ ⊢[PRAAx] le (pred m) K :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pred m) (Common.one_le_mul _ _ Common.one_le_two hf))
  have full : Γ ⊢[PRAAx] m*E ≐ K+E := by
    exact (congrMul (Common.pos_of_one_le hm) (.eqRefl E)).eqTrans (by unfold K E scaledExponent; ipra_ring)
  have split := congrMul (Prf.eqRefl (Γ := Γ) (two*m)) (eq_add_of_le hu)
  ipra_le! with [small,full,split,clock] using [K,E,levelPower,scaledExponent]

theorem upper (m f u b w I D P T p R M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hu : Γ ⊢[PRAAx] le u f)
    (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w)
    (hI : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le one P) (hT : Γ ⊢[PRAAx] le one T) (hp : Γ ⊢[PRAAx] le one p)
    (ratio : Γ ⊢[PRAAx] le P (I*T)) (width : Γ ⊢[PRAAx] le R b)
    (clock : Γ ⊢[PRAAx] le (scaledExponent m f+levelPower f+two) M)
    (factorPaid : Γ ⊢[PRAAx] le (M*(I*T)) L)
    (paid : Γ ⊢[PRAAx] le (M*weightedNumerator m f u b w
      (pw (I*T) (scaledExponent m f)*pw D (pred m))) L)
    (window : Γ ⊢[PRAAx] le (weightedDenominator f b (pw P (scaledExponent m f))*pw p (levelPower f))
      (weightedNumerator m f u b w (pw (I*T) (scaledExponent m f)*pw D (pred m))*pw R (levelPower f))) :
    let F := fact L
    let E := levelPower f
    let W := u*logNum M F b+monus f u*logNum M F w
    let C := E*(logNum M F I+logNum M F T)+logNum M F D
    let G := E*logNum M F P
    Γ ⊢[PRAAx] le (E*logNum M F p+m*G) (two*m*W+m*C+num 4*F) := by
  intro F E W C G
  let K := scaledExponent m f
  have hM := le_trans Common.one_le_two (le_trans (le_add_left _ _) clock)
  have hIT := Common.one_le_mul _ _ hI hT
  have range := remove_width f b R _ _ p hb width window
  have comparison := HarmonicPowerPair.compare hM hP hp hb hw hIT hD range paid
  have atP : Γ ⊢[PRAAx] le (logNum M F P) (logNum M F (I*T)) := harmonic_log_numerator_mono ratio
  have high := (harmonic_log_numerator_mul_bounds hM hI hT factorPaid).andE₂
  have reserve := le_trans (mul_le_mul_right (quo F M) (precision m f u M hm hf hu clock))
    (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 4) (Division.mul_quo_le (Common.pos_of_one_le hM))))
  have split (z : PTm n) := congrMul (congrMul (Common.pos_of_one_le hm) (.eqRefl E)) (.eqRefl z)
  have extra := mul_le_mul_right (logNum M F D) (le_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm (le_succ_self _))
  have Ilog := split (logNum M F (I*T))
  have Plog := split (logNum M F P)
  dsimp only [W,C,G,E,scaledExponent,F,logNum,harmonicLogNumerator] at comparison atP high reserve extra Ilog Plog ⊢
  ipra_le sl comparison + 𝔞 (levelPower f)*sl atP + 𝔞 (m*levelPower f)*sl high +
    sl reserve + sl extra with natEq Ilog - natEq Plog

#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUpperReadback
