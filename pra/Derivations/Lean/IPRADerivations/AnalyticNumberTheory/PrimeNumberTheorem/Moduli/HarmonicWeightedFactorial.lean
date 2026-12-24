import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicLogFactorial

/-! # A weighted factorial estimate for harmonic logarithms -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open DyadicLogLower (log_lower)
open HarmonicDyadic (harmonicLogNumerator harmonic_log_numerator_mul_bounds harmonic_log_numerator_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For `a = x*b` and `m² ≤ 4x`, the error from `m` copies of the
upper Stirling estimate fits in `a` copies of the logarithm of `b`. -/
theorem weighted_upper (x m b M L : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (small : Γ ⊢[PRAAx] le x b)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hM : Γ ⊢[PRAAx] le (x*b) M) (hL : Γ ⊢[PRAAx] le (M*fact (x*b)) L) :
    let a := x*b
    let F := fact L
    Γ ⊢[PRAAx] le (m*(harmonicLogNumerator M (fact a) F+a*F))
      (m*a*harmonicLogNumerator M a F+a*harmonicLogNumerator M b F) := by
  intro a F
  let logB := harmonicLogNumerator M b F
  have hb := le_trans hx small
  have ha := Common.one_le_mul x b hx hb
  have hM₁ := le_trans ha hM
  have aLen : Γ ⊢[PRAAx] le (M*a) L :=
    le_trans (mul_le_mul_left M (PsiModulus.le_fact a)) hL
  have bLe : Γ ⊢[PRAAx] le b a :=
    le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx)
  have bPaid := le_trans (mul_le_mul_left M bLe)
    (le_trans aLen (PsiModulus.le_fact L))
  have logLower : Γ ⊢[PRAAx] le (num 16*F) logB := log_lower M F b hM₁ wide bPaid
  have oneLog : Γ ⊢[PRAAx] le (num 3*F) logB := le_trans (by ipra_le!) logLower
  have oneUnit : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM₁))
      (Division.mul_quo_le (Common.pos_of_one_le hM₁))
  have product := (harmonic_log_numerator_mul_bounds hM₁ hx hb aLen).andE₂
  have atB := harmonic_log_numerator_mono (M := M) (F := F) small
  have logErr : Γ ⊢[PRAAx] le (harmonicLogNumerator M a F+two*F) (num 3*logB) := by
    ipra_le! with [product, atB, oneLog, oneUnit] using [a,F,logB]
  have mFour := le_trans (le_congr (.eqRefl m) (Common.pw_two m) (le_base_pw Common.one_le_two)) rank
  have bLarge : Γ ⊢[PRAAx] le (num 12) b := by
    have pow := le_congr (pw_numeral 2 4) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (show Γ ⊢[PRAAx] le (num 4) (num 34) by ipra_le!))
    exact le_trans (show Γ ⊢[PRAAx] le (num 12) (num 16) by ipra_le!) (le_trans pow wide)
  have mThree : Γ ⊢[PRAAx] le (num 3*m) a := by
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3) mFour))
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left x bLarge))
  have errorPaid : Γ ⊢[PRAAx] le (m*(harmonicLogNumerator M a F+two*F)) (a*logB) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left m logErr)) (mul_le_mul_right logB mThree)
  have stirling := upper a M L ha hM hL
  ipra_le! with [mul_le_mul_left m stirling,errorPaid] using [F,logB]

#print axioms weighted_upper

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial
