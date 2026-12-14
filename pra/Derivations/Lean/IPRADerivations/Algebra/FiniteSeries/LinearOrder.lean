import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous

/-! # A homogeneous linear form has order at least one in the packed word -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_linear_vanish (q F d L B : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one B) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d L) B (wordBlock d L) := by
  have low := word_homogeneous_vanish _ _ _ _ _ _ hom
  ipra_rw [Common.mul_one_right (wordBlock d L)] at low using [subst_jetVanish]
  exact low

#print axioms word_linear_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
