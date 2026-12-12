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

def accuracy (b : PTm n) := num 8*b*b

theorem loss (A d s f Z : PTm n)
    (hZ : Γ ⊢[PRAAx] le one Z)
    (small : Γ ⊢[PRAAx] le (A*f) Z)
    (dim : Γ ⊢[PRAAx] le (Z*d) (Z*s+f*d)) :
    Γ ⊢[PRAAx] le (A*d) (A*s+d) :=
  Common.mul_cancel_le hZ (by ipra_le 𝔞 A * sl dim + 𝔞 d * sl small)

theorem positive (A d s : PTm n)
    (hA : Γ ⊢[PRAAx] le two A) (hd : Γ ⊢[PRAAx] le one d)
    (dim : Γ ⊢[PRAAx] le (A*d) (A*s+d)) : Γ ⊢[PRAAx] le one s :=
  SpreadSelectionDecay.one_le_right_factor (a := A)
    (by ipra_le sl dim + 𝔞 d * sl hA + sl hd)

theorem ratio (E A d s : PTm n)
    (room : Γ ⊢[PRAAx] le (num 80*(E+one)+num 3) (num 3*A))
    (dim : Γ ⊢[PRAAx] le (A*d) (A*s+d)) :
    Γ ⊢[PRAAx] le (num 16*(E+one)*(two*A+num 3)*d) ((num 32*(E+one)+num 3)*A*s) := by
  ipra_le (32 * (𝔞 E + 1) + 3) * sl dim + 𝔞 d * sl room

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
