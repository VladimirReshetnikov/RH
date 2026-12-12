import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic

/-! The powered lower bound on the exceptional prime gives the
logarithmic level placement at a common finite harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelReadback

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open FinalLevelTargetPower (levelPower scaledExponent weightedNumerator weightedDenominator)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_mono (M F x y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (order : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (logNum M F x) (logNum M F y) := by
  have base : Γ ⊢[PRAAx] le (S M F) (S (M*y) F) :=
    S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hy))
  exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (eq_add_of_le base)
    (S_mono F (mul_le_mul_left M order)))

private theorem prefix_paid (x y M L : PTm n) (hy : Γ ⊢[PRAAx] le one y)
    (paid : Γ ⊢[PRAAx] le (M*(x*y)) L) : Γ ⊢[PRAAx] le (M*x) L :=
  le_trans (mul_le_mul_left M (le_congr (Common.mul_one_right x) (.eqRefl _) (mul_le_mul_left x hy))) paid

private theorem suffix_paid (x y M L : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (paid : Γ ⊢[PRAAx] le (M*(x*y)) L) : Γ ⊢[PRAAx] le (M*y) L :=
  le_trans (mul_le_mul_left M (le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y hx))) paid

private theorem lower_pair (x y a b M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (paid : Γ ⊢[PRAAx] le (M*(pw x a*pw y b)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (a*logNum M F x+b*logNum M F y) (logNum M F (pw x a*pw y b)) := by
  intro F
  have left := harmonic_log_numerator_pow_bounds hM hx (prefix_paid (pw x a) (pw y b) M L (pw_one_le hy b) paid)
  have right := harmonic_log_numerator_pow_bounds hM hy (suffix_paid (pw x a) (pw y b) M L (pw_one_le hx a) paid)
  exact le_trans (add_le_add₂ left.andE₁ right.andE₁)
    (harmonic_log_numerator_mul_bounds hM (pw_one_le hx a) (pw_one_le hy b) paid).andE₁

private theorem upper_triple (x y z a b c M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hy : Γ ⊢[PRAAx] le one y) (hz : Γ ⊢[PRAAx] le one z)
    (paid : Γ ⊢[PRAAx] le (M*((pw x a*pw y b)*pw z c)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (logNum M F ((pw x a*pw y b)*pw z c))
      (a*logNum M F x+b*logNum M F y+c*logNum M F z+(a+b+c+two)*quo F M) := by
  intro F
  let A := pw x a
  let B := pw y b
  let C := pw z c
  have hA := pw_one_le hx a
  have hB := pw_one_le hy b
  have hC := pw_one_le hz c
  have hAB := Common.one_le_mul A B hA hB
  have ab := prefix_paid (A*B) C M L hC paid
  have left := harmonic_log_numerator_pow_bounds hM hx (prefix_paid A B M L hB ab)
  have mid := harmonic_log_numerator_pow_bounds hM hy (suffix_paid A B M L hA ab)
  have right := harmonic_log_numerator_pow_bounds hM hz (suffix_paid (A*B) C M L hAB paid)
  have both := (harmonic_log_numerator_mul_bounds hM hA hB ab).andE₂
  have all := (harmonic_log_numerator_mul_bounds hM hAB hC paid).andE₂
  ipra_le! with [left.andE₂,mid.andE₂,right.andE₂,both,all] using [A,B,C,F,logNum,harmonicLogNumerator]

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
  have a := lower_pair b w (two*(m*u)) (two*(m*monus f u)) M L hM hb hw (prefix_paid A B M L hB payU)
  have b₁ := lower_pair (I*T) D K (pred m) M L hM hIT hD (suffix_paid A B M L hA payU)
  have sum := (harmonic_log_numerator_mul_bounds hM hA hB payU).andE₁
  have left := le_trans (add_le_add₂ a b₁) sum
  have mono := log_mono M F U V hV range
  have right := upper_triple b P p (num 15*f) K E M L hM hb hP hp payV
  have same := le_trans left (le_trans mono right)
  have IandT := (harmonic_log_numerator_mul_bounds hM hI hT factorPaid).andE₁
  ipra_le! with [same,mul_le_mul_left K IandT] using [W,F,logNum,harmonicLogNumerator]

#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelReadback
