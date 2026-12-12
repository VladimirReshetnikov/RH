import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCentre

/-! The signed period expression on the common mesh has a positive
numerator and pays the published allowance for one added jet box. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPeriod

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchLevelReadback (log_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def period (E F cp cn C G : PTm n) :=
  monus (E*(F+cp)+C) (E*cn+G)

theorem scaled_lower (b I D P T E M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (hT : Γ ⊢[PRAAx] le one T)
    (principal : Γ ⊢[PRAAx] le (pw b (num 20)) I)
    (piRatio : Γ ⊢[PRAAx] le P (b*T))
    (principalPaid : Γ ⊢[PRAAx] le (M*pw b (num 20)) L)
    (piPaid : Γ ⊢[PRAAx] le (M*(b*T)) L)
    (scale : Γ ⊢[PRAAx] le (fact L) (logNum M (fact L) b)) :
    let F := fact L
    let A := logNum M F b
    Γ ⊢[PRAAx] le (E*logNum M F P+num 18*E*A)
      (E*(logNum M F I+logNum M F T)+logNum M F D) := by
  intro F A
  have I₁ := le_trans (pw_one_le hb _) principal
  have Ilog := le_trans (harmonic_log_numerator_pow_bounds hM hb principalPaid).andE₁
    (log_mono M F (pw b (num 20)) I I₁ principal)
  have Plog := le_trans (log_mono M F P (b*T) (Common.one_le_mul b T hb hT) piRatio)
    (harmonic_log_numerator_mul_bounds hM hb hT piPaid).andE₂
  have unitPaid : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM))
      (Division.mul_quo_le (Common.pos_of_one_le hM))
  have bound : Γ ⊢[PRAAx] le (logNum M F P+num 18*A) (logNum M F I+logNum M F T) := by
    ipra_le! with [Ilog,Plog,le_trans unitPaid scale] using [F,A,logNum,harmonicLogNumerator]
  ipra_le! with [mul_le_mul_left E bound] using [A]

/-- Interpret the signed period at denominator E times F as a natural
numerator and pay the 30-log-base budget for one slack box. -/
theorem paid (E F cp cn C G A Q : PTm n)
    (base : Γ ⊢[PRAAx] le (num 16*F) A)
    (centre : Γ ⊢[PRAAx] le (cp+cn) A)
    (quotient : Γ ⊢[PRAAx] le Q F)
    (lower : Γ ⊢[PRAAx] le (G+num 18*E*A) C)
    (upper : Γ ⊢[PRAAx] le C (G+num 23*E*(A+Q))) :
    let V := period E F cp cn C G
    Γ ⊢[PRAAx] (E*cn+G+V ≐ E*(F+cp)+C) ⋏
      le (num 17*E*A) V ⋏ le (two*E*A+V+num 4*E*Q) (num 30*E*A) := by
  intro V
  have centerPaid := mul_le_mul_left E centre
  have pos : Γ ⊢[PRAAx] le (E*cn+G+num 17*E*A) (E*(F+cp)+C) := by
    ipra_le! with [centerPaid,lower]
  have exactSub : Γ ⊢[PRAAx] E*cn+G+V ≐ E*(F+cp)+C :=
    (eq_add_of_le (le_trans (le_add_right _ _) pos)).eqSymm
  have above : Γ ⊢[PRAAx] le (num 17*E*A) V := by
    ipra_le! with [exactSub,pos]
  have room : Γ ⊢[PRAAx] le (E*(F+cp)+C) (E*cn+G+num 26*E*A) := by
    have errors : Γ ⊢[PRAAx] le (F+num 23*Q) (two*A) := by
      ipra_le! with [mul_le_mul_right F (show Γ ⊢[PRAAx] le (num 24) (num 32) by ipra_le!),
        mul_le_mul_left (num 23) quotient,mul_le_mul_left two base]
    ipra_le! with [centerPaid,upper,mul_le_mul_left E errors]
  have Vhi : Γ ⊢[PRAAx] le V (num 26*E*A) := by ipra_le! with [exactSub,room]
  have coins : Γ ⊢[PRAAx] le (num 4*E*Q) (E*A) := by
    ipra_le! with [mul_le_mul_left (num 4*E) quotient,mul_le_mul_left E base]
  exact .andI exactSub (.andI above (by ipra_le! with [Vhi,coins]))

#print axioms scaled_lower
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPeriod
