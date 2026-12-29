import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Strict bounds on geometric sums

For at least two summands the base is detected by the sum. If the
base is one modulo D, a sum of fewer than D terms returns its length. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r x y D : PTm n}

theorem series_mono (r : PTm n) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (series x r) (series y r) := by
  apply sum_le_params
  ipra_enter [_hi] with [h] using [subst_inst2]
  simp [inst2,powers,pw]
  exact pw_le_pw _ h

theorem series_strict (hr : Γ ⊢[PRAAx] le two r) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] lt (series x r) (series y r) := by
  have e := Common.pos_of_one_le (Common.one_le_pred hr)
  have mono := series_mono (pred r) (le_of_lt h)
  have strict : Γ ⊢[PRAAx] lt (pw x (pred r)) (pw y (pred r)) := by
    ipra_rw [e]
    exact Common.pw_lt_pw _ h
  ipra_rw [Common.pos_of_one_le (le_trans Common.one_le_two hr),series_succ,series_succ] using [subst_series]
  exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ mono strict)

theorem series_below_power (r : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (series q r) (pw q r) := by
  have two := mul_le_mul_right (series q r) hq
  have eq := telescoping (Γ := Γ) q r
  ipra_le! with [two,eq]

theorem series_residue (hr : Γ ⊢[PRAAx] le two r) (hd : Γ ⊢[PRAAx] lt r D)
    (h : Γ ⊢[PRAAx] rem q D ≐ one) :
    Γ ⊢[PRAAx] rem (series q r) D ≐ r := by
  have hd₁ := lt_of_le_of_lt (le_trans Common.one_le_two hr) hd
  have pos := Common.pos_of_two_le hd₁
  have e := h.eqTrans (rem_of_lt pos hd₁).eqSymm
  exact (series_same pos e r).eqTrans ((congrAp2 remF (series_one r) (.eqRefl _)).eqTrans
    (rem_of_lt pos hd))

#print axioms series_mono
#print axioms series_strict
#print axioms series_below_power
#print axioms series_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
