import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMargin
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds

/-! Plan for all possible prefix lengths at once. The sensitivity
used by the Gram determinant is monotone in the number of
selected columns, including the empty prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicSensitivity (sensitivity)
open RationalCofactorMinorBounds (factorial_mono)
open TerminalGeneratorMargin (demand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sensitivity_mono {r v : PTm n} (B : PTm n) (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (sensitivity r B) (sensitivity v B) := by
  have hp : Γ ⊢[PRAAx] le (pred r) (pred v) := by
    ipra_cases (zero_or_succ r) as [hz,hs] with [h]
    · exact le_congr ((congrPred hz).eqTrans pred_zero).eqSymm (.eqRefl _) (zero_le _)
    · have hv := Common.pos_of_one_le (le_trans (Common.one_le_of_pos hs) h)
      exact (succ_monus_succ _ _).eqSymm.eqTrans (le_congr hs hv h)
  exact Common.mul_le_mul
    (Common.mul_le_mul (Common.mul_le_mul (pw_le_pw_exp Common.one_le_two h) (factorial_mono _ _ h)) h)
    (pw_le_pw_exp (le_add_left _ _) hp)

theorem demand_mono {r v : PTm n} (b E B L₀ M₀ L M : PTm n) (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (demand b r E B L₀ M₀ L M) (demand b v E B L₀ M₀ L M) :=
  add_le_add₂ (add_le_add₂ (le_refl _)
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_right _ (sensitivity_mono _ h))))) (le_refl _)

#print axioms sensitivity_mono
#print axioms demand_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
