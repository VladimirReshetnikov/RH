import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixScale

/-! # The prefix step at the distinguished factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.PlacePrefix

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c k m r Q D X A u v E a Y Z : PTm n}

/-- When the distinguished cell enters, its contribution was absent
from the old budget. The new budget charges its actual value once. -/
theorem same (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one Q)
    (step : Γ ⊢[PRAAx] le (Q * Z) (two * (X*E) * Y + Q*Q))
    (prior : Γ ⊢[PRAAx] le Y (budget c Q X m a k))
    (index : Γ ⊢[PRAAx] k ≐ m) (value : Γ ⊢[PRAAx] E ≐ a) :
    Γ ⊢[PRAAx] le Z (budget c Q X m a (succ k)) := by
  have before := (congrMonus (.eqRefl k) index.eqSymm).eqTrans (monus_self k)
  have after : Γ ⊢[PRAAx] monus (succ k) k ≐ one := (Common.monus_succ_of_le (le_refl k)).eqTrans (congrSucc (monus_self k))
  have next := (congrMonus (.eqRefl (succ k)) index.eqSymm).eqTrans after
  have room := coefficient_pos k hc
  unfold budget at prior ⊢
  ipra_rw [before] at prior using [subst_coefficient]
  ipra_rw [value] at step
  ipra_rw [coefficient_succ,next] using [subst_coefficient]
  apply Common.mul_cancel_le hq
  ipra_le sl step + 𝔞 (two * X * a) * sl prior + 𝔞 (Q*Q) * sl room +
    𝔞 (two * c * coefficient c k * Q * Q) +
    (2 * sl hc + 1) * 𝔞 (coefficient c k * Q * X * a)

#print axioms same

end LeanProofs.IPRA.Analysis.PlacePrefix
