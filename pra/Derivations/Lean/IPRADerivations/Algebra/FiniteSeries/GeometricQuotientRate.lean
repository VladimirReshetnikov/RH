import IPRADerivations.Algebra.FiniteSeries.GeometricQuotientSum

/-! # Raising the rate shortens the prefix that must vanish -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem skipped_mono {f : PTm 2} {x L V W p s r : PTm n}
    (rate : Γ ⊢[PRAAx] le V W) (early : Γ ⊢[PRAAx] skipped f x L V p s r) :
    Γ ⊢[PRAAx] skipped f x L W p s r := by
  unfold skipped at early ⊢
  ipra_enter [hi,small] with [rate]
  exact (early.allOpen.wk.wk.impE hi).impE (lt_of_le_of_lt (mul_le_mul_right _ rate) small)

#print axioms skipped_mono

end LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum
