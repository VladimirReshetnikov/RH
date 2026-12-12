import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchPeriod

/-! Apply the paid period at its own denominator to the actual
logarithmic growth of a finite jet row. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchScaledJet

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchPeriod (period)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jet (M L E V j : PTm n) := E*logNum M (fact L) (fact j)+j*V

theorem row (l r e b M L E V : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r+e))
    (box : Γ ⊢[PRAAx] le (r+e) (pw b two))
    (paid : Γ ⊢[PRAAx] le (M*(fact r*pw (pw b two) e)) L)
    (unitPrice :
      let F := fact L
      let A := logNum M F b
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A)) :
    Γ ⊢[PRAAx] le (jet M L E V l) (jet M L E V r+e*(num 30*E*logNum M (fact L) b)) := by
  let F := fact L
  let A := logNum M F b
  have shape := TerminalGainArchJetRows.above_at_weight l r e b M L zero hM hb he len box paid
  have factor : Γ ⊢[PRAAx] le (logNum M F (fact l))
      (logNum M F (fact r)+e*(two*A+num 4*quo F M)) := by
    ipra_le! with [shape] using [TerminalGainArchJetRows.jet,F,A]
  have jetCost := mul_le_mul_left E factor
  have sizeCost := mul_le_mul_right V len
  have rowCost := mul_le_mul_left e unitPrice
  ipra_le! with [jetCost,sizeCost,rowCost] using [jet,F,A]

#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchScaledJet
