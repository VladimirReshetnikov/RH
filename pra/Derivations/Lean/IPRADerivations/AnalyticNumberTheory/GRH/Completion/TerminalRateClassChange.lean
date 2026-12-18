import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchPriceJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramMean

/-! # The difference between the class-one gain and the marked jets

Keep the actual number of marked places throughout the level estimate.
Subtracting the weighted log mean cancels the two centers exactly. The
result retains both the nonnegative level slack and the mean discrepancy. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slack (f m a E Y W cp cn A P H : PTm n) :=
  monus (f*E*m*a*(Y+cp)+f*a*E*P+num 32*(f*E*a)*A)
    (f*m*H+E*m*a*W+f*E*m*a*cn)

theorem marked (f m a E Y W cp cn A P F V C G J : PTm n)
    (period : Γ ⊢[PRAAx] E*cn+G+V ≐ E*(F+cp)+C)
    (level : Γ ⊢[PRAAx] le (f*E*m*(J+a*F)+E*m*a*W+f*a*m*C)
      (f*E*m*a*Y+f*a*E*P+f*a*m*G+num 32*(f*E*a)*A)) :
    let H := E*J+a*V
    Γ ⊢[PRAAx] f*m*H+E*m*a*W+f*E*m*a*cn+slack f m a E Y W cp cn A P H ≐
      f*E*m*a*(Y+cp)+f*a*E*P+num 32*(f*E*a)*A := by
  intro H
  have h := congrMul (Prf.eqRefl (Γ := Γ) (f*m*a)) period
  exact (eq_add_of_le (by ipra_le! with [level,h] using [H])).eqSymm

theorem difference (q c f x b N B S E m H P A u X Y W cp cn y t d R gp gn : PTm n)
    (count : Γ ⊢[PRAAx] f ≐ c*q)
    (mean : Γ ⊢[PRAAx] W+u*y+f*t+d ≐ f*Y+u*t)
    (marked : let a := x*b
      Γ ⊢[PRAAx] f*m*H+E*m*a*W+f*E*m*a*cn+R ≐
        f*E*m*a*(Y+cp)+f*a*E*P+num 32*(f*E*a)*A)
    (gain : let h := x*B*(N*S)
      Γ ⊢[PRAAx] q*(N*B)*X+b*(gn+h*(u*t+c*q*cn)) ≐ b*(gp+h*(u*y+c*q*(t+cp)))) :
    let Z := N*B
    let a := x*b
    Γ ⊢[PRAAx] q*Z*(S*c*m*H)+S*Z*R+E*m*b*gp ≐
      q*Z*(S*c*E*a*P+E*m*X)+E*m*b*gn+E*S*a*Z*(m*d+num 32*f*A) := by
  dsimp only at marked gain ⊢
  ipra_rw [count] at marked
  ipra_rw [count] at mean
  ipra_rw [count]
  ipra_lc 𝔞 (S*(N*B))*natEq marked - 𝔞 (E*m)*natEq gain - 𝔞 (E*m*(x*b)*S*(N*B))*natEq mean

#print axioms marked
#print axioms difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange
