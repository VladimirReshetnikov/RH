import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMargin
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianSensitivityOrder

/-! Plan for all possible prefix lengths at once. The sensitivity
used by the Gram determinant is monotone in the number of
selected columns, including the empty prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGeneratorMargin (demand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias sensitivity_mono := GaussianCharacteristicSensitivity.sensitivity_mono

theorem demand_mono {r v : PTm n} (b E B L₀ M₀ L M : PTm n) (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (demand b r E B L₀ M₀ L M) (demand b v E B L₀ M₀ L M) :=
  add_le_add₂ (add_le_add₂ (le_refl _)
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_right _ (sensitivity_mono _ h))))) (le_refl _)

#print axioms sensitivity_mono
#print axioms demand_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
