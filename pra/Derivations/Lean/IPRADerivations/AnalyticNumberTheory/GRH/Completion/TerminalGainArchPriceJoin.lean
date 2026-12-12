import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchComputedChain

/-! Apply the selected level saving at all marked places and combine it
with the two halves of the cubic logarithmic error. The positive and
negative parts of the stored centre remain on their respective sides
of the cleared inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPriceJoin

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply the level compensation by the actual marked place count
and cancel the period's logarithmic components. -/
theorem marked (f m u a E F W X Y A P cp cn C B V : PTm n)
    (hu : Γ ⊢[PRAAx] le u f)
    (period : Γ ⊢[PRAAx] E*cn+B+V ≐ E*(F+cp)+C)
    (saving : Γ ⊢[PRAAx] le (f*E*m*(X+a*F)+E*m*a*W+f*a*m*C)
      (f*E*m*a*Y+f*a*E*P+f*a*m*B+num 32*(f*E*a)*A)) :
    Γ ⊢[PRAAx] le (f*m*u*(E*X+a*V)+E*m*u*a*W+f*E*m*u*a*cn)
      (f*E*m*u*a*(Y+cp)+f*a*E*u*P+num 32*(f*f*E*a)*A) := by
  have weighted := mul_le_mul_left u saving
  have middle := congrMul (Prf.eqRefl (Γ := Γ) (f*m*u*a)) period
  have round := mul_le_mul_right (num 32*(f*E*a)*A) hu
  ipra_le! with [weighted,middle,round]

/-- The accumulated diagrams, finite branch costs and compensated
marked-place excess fit in the original cubic-logarithm allowance. -/
theorem total (f m u a k E F W X Y A P cp cn C B V R J O : PTm n)
    (hu : Γ ⊢[PRAAx] le u f)
    (period : Γ ⊢[PRAAx] E*cn+B+V ≐ E*(F+cp)+C)
    (saving : Γ ⊢[PRAAx] le (f*E*m*(X+a*F)+E*m*a*W+f*a*m*C)
      (f*E*m*a*Y+f*a*E*P+f*a*m*B+num 32*(f*E*a)*A))
    (rows : Γ ⊢[PRAAx] le (two*(F*F)*R)
      (two*(F*F)*(m*(u*(E*X+a*V)+k*J))+E*f*a*pw A (num 3)))
    (branch : Γ ⊢[PRAAx] le (two*(F*F)*(O+num 32*f*a*A)) (f*a*pw A (num 3))) :
    Γ ⊢[PRAAx] le (two*(F*F)*(f*R+f*E*O+E*m*u*a*W+f*E*m*u*a*cn))
      (two*(F*F)*(f*m*k*J+f*E*m*u*a*(Y+cp)+f*E*a*u*P)+two*(E*f)*(f*a*pw A (num 3))) := by
  have level := mul_le_mul_left (two*(F*F)) (marked f m u a E F W X Y A P cp cn C B V hu period saving)
  have lift := mul_le_mul_left f rows
  have slack := mul_le_mul_left (E*f) branch
  ipra_le! with [lift,level,slack]

#print axioms marked
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPriceJoin
