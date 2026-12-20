import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogLevel

/-! Dimension loss from restriction of the domain at the actual
arithmetic weight base. The admissible numerical error is
`1/(8*b²)`, as in the short-column argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedBudget

open_ipra
open PrimeRemainderAdmissibleMultiple (weightBase)
open SpreadWeightLogLevel (weight_base_size)
open TerminalLongFormBudget (rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem room (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le two N) (hqN : Γ ⊢[PRAAx] le q N) :
    let b := weightBase q N
    Γ ⊢[PRAAx] le (num 80*(rankFactor N b+one)+num 3) (num 3*accuracy b) := by
  intro b
  have pos := le_trans Common.one_le_two hN
  have size : Γ ⊢[PRAAx] le (num 8*(N*N)) b :=
    le_trans (Common.mul_le_mul
      (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (by ipra_le!)))
      (le_congr (Common.pw_two N) (.eqRefl _) (pw_le_pw_exp pos (by ipra_le!))))
      (weight_base_size q N hq hN hqN)
  have large : Γ ⊢[PRAAx] le (num 4) (N*N) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hN hN)
  have hb : Γ ⊢[PRAAx] le one b := by ipra_le! with [large,size]
  unfold rankFactor accuracy
  ipra_le 24 * 𝔞 b * sl size + 32 * sl (Common.mul_le_mul large hb) + 45

#print axioms room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedBudget
