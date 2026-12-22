import IPRADerivations.Algebra.FiniteSeries.GeometricQuotientSum

/-! # A zero total covers every prefix

A positive multiple of a finite sum of naturals can vanish only
when each term vanishes. This suffices for the early test at every
scale, including the choice V = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem skipped_of_scaled_zero (f : PTm 2) (x L V p s r μ : PTm n)
    (hμ : Γ ⊢[PRAAx] le one μ) (off : Γ ⊢[PRAAx] μ*ap2 (sumF f) r x ≐ zero) :
    Γ ⊢[PRAAx] skipped f x L V p s r := by
  have vanish := Common.mul_cancel_eq (Common.pos_of_one_le hμ) (off.eqTrans (mul_zero μ).eqSymm)
  unfold skipped
  ipra_enter [hi,_short] with [vanish] using [subst_ap2]
  exact sum_zero_elim f vanish hi

#print axioms skipped_of_scaled_zero

end LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum
