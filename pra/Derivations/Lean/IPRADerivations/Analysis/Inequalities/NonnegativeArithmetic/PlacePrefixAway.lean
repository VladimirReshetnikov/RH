import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixScale

/-! # Passing a small factor in the prefix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.PlacePrefix

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c k m r Q D X A u v E a Y Z : PTm n}

/-- An ordinary cell costs 2c in the main term. The remaining one
in the growth factor absorbs the multiplication error. -/
theorem away (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one Q)
    (step : Γ ⊢[PRAAx] le (Q * Z) (two * (X*E) * Y + Q*Q))
    (prior : Γ ⊢[PRAAx] le Y (budget c Q X m a k))
    (off : Γ ⊢[PRAAx] le (X*E) (c*Q)) :
    Γ ⊢[PRAAx] le Z (budget c Q X m a (succ k)) := by
  have mono : Γ ⊢[PRAAx] le (monus k m) (monus (succ k) m) :=
    Order.monus_le_of_le_add (le_trans (le_succ_self k) (Common.le_add_monus _ m))
  have room := coefficient_pos k hc
  unfold budget at prior ⊢
  ipra_rw [coefficient_succ] using [subst_coefficient]
  apply Common.mul_cancel_le hq
  ipra_le sl step + 𝔞 (two * Y) * sl off + 𝔞 (two * c * Q) * sl prior +
    𝔞 (two * c * Q * coefficient c k * X * a) * sl mono + 𝔞 (Q*Q) * sl room +
    𝔞 (Q * coefficient c k * X * monus (succ k) m * a)

#print axioms away

end LeanProofs.IPRA.Analysis.PlacePrefix
