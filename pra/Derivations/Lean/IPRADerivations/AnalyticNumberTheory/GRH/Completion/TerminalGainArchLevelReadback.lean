import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicPowerPair
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic

/-! The powered lower bound on the exceptional prime gives the
logarithmic level placement at a common finite harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelReadback

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open HarmonicPowerPair (bounds left_paid right_paid upper_triple)
open FinalLevelTargetPower (levelPower scaledExponent weightedNumerator weightedDenominator)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_mono (M F x y : PTm n)
    (_hy : Γ ⊢[PRAAx] le one y) (order : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (logNum M F x) (logNum M F y) :=
  harmonic_log_numerator_mono order

/-- Read the lower power inequality in the same logarithms that
appear in the source's mean of the marked and unmarked weights. -/
theorem lower (m f u b w I D P T p M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w)
    (hI : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le one P) (hT : Γ ⊢[PRAAx] le one T) (hp : Γ ⊢[PRAAx] le one p)
    (factorPaid : Γ ⊢[PRAAx] le (M*(I*T)) L)
    (paid : let U := weightedNumerator m f u b w (pw (I*T) (scaledExponent m f)*pw D (pred m))
      let V := weightedDenominator f b (pw P (scaledExponent m f))*pw p (levelPower f)
      Γ ⊢[PRAAx] le (M*(U+V)) L)
    (range : Γ ⊢[PRAAx] le (weightedNumerator m f u b w (pw (I*T) (scaledExponent m f)*pw D (pred m)))
      (weightedDenominator f b (pw P (scaledExponent m f))*pw p (levelPower f))) :
    let F := fact L
    let E := levelPower f
    let K := scaledExponent m f
    let W := u*logNum M F b+monus f u*logNum M F w
    Γ ⊢[PRAAx] le (two*m*W+K*(logNum M F I+logNum M F T)+pred m*logNum M F D)
      (E*logNum M F p+num 15*f*logNum M F b+K*logNum M F P+
        (num 15*f+K+E+two)*quo F M) := by
  intro F E K W
  let A := pw b (two*(m*u))*pw w (two*(m*monus f u))
  let B := pw (I*T) K*pw D (pred m)
  let U := A*B
  let V := (pw b (num 15*f)*pw P K)*pw p E
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos [hb,hw] using [A]
  have hIT := Common.one_le_mul (I) T hI hT
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos [hIT,hD] using [B]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos [hb,hP,hp] using [V]
  have payU : Γ ⊢[PRAAx] le (M*U) L := le_trans (mul_le_mul_left M (le_add_right U V)) paid
  have payV : Γ ⊢[PRAAx] le (M*V) L := le_trans (mul_le_mul_left M (le_add_left V U)) paid
  have a := (bounds hM hb hw (left_paid A B hB payU)).andE₁
  have b₁ := (bounds hM hIT hD (right_paid A B hA payU)).andE₁
  have sum := (harmonic_log_numerator_mul_bounds hM hA hB payU).andE₁
  have left := le_trans (add_le_add₂ a b₁) sum
  have mono := log_mono M F U V hV range
  have right := upper_triple hM hb hP hp payV
  have same := le_trans left (le_trans mono right)
  have IandT := (harmonic_log_numerator_mul_bounds hM hI hT factorPaid).andE₁
  ipra_le! with [same,mul_le_mul_left K IandT] using [W,F,logNum,harmonicLogNumerator]

#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelReadback
