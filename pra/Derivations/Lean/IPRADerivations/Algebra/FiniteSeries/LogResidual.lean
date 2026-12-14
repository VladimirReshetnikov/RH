import IPRADerivations.Algebra.FiniteSeries.LogNorm
import IPRADerivations.Algebra.FiniteSeries.OppositeScale

/-! # Cancel the Euler derivative of a norm times a correction

If the averaged logarithmic derivative is mV, multiply the norm
by H^m where H has logarithmic derivative −V. Only the derivative
of the result has to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem log_euler_residual (q F R S d L z s A U H V m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hU : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) U)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (row : Γ ⊢[PRAAx] logEuler q F R S d L A U)
    (hH : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) H)
    (corr : Γ ⊢[PRAAx] logEuler q F R S d L H (jetScale q F (wordLength d L) (pred q) V))
    (project : Γ ⊢[PRAAx] twistSum q F R S d L z s U m ≐ jetScale q F (wordLength d L) m V) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetMul q F R S N
      (twistNorm q F R S d L z s A m) (jetPower q F R S N H m)) ≐ jetZero q F N := by
  have data := log_euler_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
    (twist_norm_support q F R S d L z s A m hA)
    (jet_support_power _ _ _ _ _ _ _ _ m (word_mask_zero _ _) (word_support_closed _ _) hH)
    (log_euler_norm _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA hU fixed row)
    (log_euler_power _ _ _ _ _ _ _ _ _ hq hF hR hH corr)
  have cancel := (jet_add_congr q F (wordLength d L) project
    (.eqRefl (jetScale q F (wordLength d L) m (jetScale q F (wordLength d L) (pred q) V)))).eqTrans
      (jet_opposite_scale _ _ _ _ _ (le_trans Common.one_le_two hq))
  exact data.eqTrans ((jet_mul_congr _ _ _ _ _ (.eqRefl _) cancel).eqTrans (jet_mul_zero _ _ _ _ _ _))

#print axioms log_euler_residual

end LeanProofs.IPRA.Algebra.FiniteSeries
