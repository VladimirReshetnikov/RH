import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback

/-! The exceptional level pays the source's marked jet excess,
with the same allowance of 32 times the log of the weight base. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCompensation

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchLevelReadback (log_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_log (b I D P T E M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (principal : Γ ⊢[PRAAx] le I (pw b (num 22)))
    (discriminant : Γ ⊢[PRAAx] le D (pw b E))
    (piLower : Γ ⊢[PRAAx] le one P) (piRatio : Γ ⊢[PRAAx] le T P)
    (pPaid : Γ ⊢[PRAAx] le (M*pw b (num 22)) L)
    (dPaid : Γ ⊢[PRAAx] le (M*pw b E) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (E*(logNum M F I+logNum M F T)+logNum M F D)
      (E*logNum M F P+num 23*E*(logNum M F b+quo F M)) := by
  intro F
  have Ilog := le_trans (log_mono M F I (pw b (num 22)) (pw_one_le hb _) principal)
    (harmonic_log_numerator_pow_bounds hM hb pPaid).andE₂
  have Dlog := le_trans (log_mono M F D (pw b E) (pw_one_le hb _) discriminant)
    (harmonic_log_numerator_pow_bounds hM hb dPaid).andE₂
  have piLog := log_mono M F T P piLower piRatio
  ipra_le! with [mul_le_mul_left E Ilog,mul_le_mul_left E piLog,Dlog] using [F,logNum,harmonicLogNumerator]

/-- Combine the cleared Stirling error with the lower placement of
the exceptional prime and an upper bound for the scaled field log. -/
theorem compensated (m f a W X Y A B C G F M : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f)
    (logB : Γ ⊢[PRAAx] le F B)
    (jet : Γ ⊢[PRAAx] le (m*(X+a*F)) (m*a*Y+a*B))
    (field : Γ ⊢[PRAAx] le C (G+num 23*(two*f)*(B+quo F M)))
    (placement :
      let E := two*f
      let K := E*pred m
      Γ ⊢[PRAAx] le (two*m*W+pred m*C)
        (E*A+num 15*f*B+pred m*G+(num 15*f+K+E+two)*quo F M))
    (clock : Γ ⊢[PRAAx] le (num 15*f+(two*f)*pred m+two*f+two+num 23*(two*f)) M) :
    let E := two*f
    Γ ⊢[PRAAx] le (f*E*m*(X+a*F)+E*m*a*W+f*a*m*C)
      (f*E*m*a*Y+f*a*E*A+f*a*m*G+num 32*(f*E*a)*B) := by
  intro E
  let k := pred m
  let R := num 15*f+E*k+E+two+num 23*E
  let Q := quo F M
  have hM : Γ ⊢[PRAAx] le one M := by
    have hR : Γ ⊢[PRAAx] le one R := by ipra_le! with [hf] using [R,E]
    exact le_trans hR clock
  have cost : Γ ⊢[PRAAx] le (R*Q) (f*B) :=
    le_trans (mul_le_mul_right Q clock)
      (le_trans (Division.mul_quo_le (Common.pos_of_one_le hM))
        (le_trans logB (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hf))))
  have split := Common.pos_of_one_le hm
  have splitC := congrMul (congrMul (Prf.eqRefl (Γ := Γ) (f*a)) split) (.eqRefl C)
  have splitG := congrMul (congrMul (Prf.eqRefl (Γ := Γ) (f*a)) split) (.eqRefl G)
  ipra_le! with [mul_le_mul_left (f*E) jet,mul_le_mul_left (f*a) placement,
    mul_le_mul_left (f*a) field,mul_le_mul_left (f*a) cost,splitC,splitG] using [R,E,k,Q]

#print axioms scaled_log
#print axioms compensated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCompensation
