import IPRADerivations.Core.Header
import IPRADerivations.Core.CommonLemmas

/-! # Dyadic discrepancy from a power bound

Once v reaches 2^(eb), a saving of one power of v absorbs the
e-th power of the factor 2^b. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra

theorem dyadic_of_power {n : ℕ} {Γ : List (Fm PTm n)} {d H e v b : PTm n}
    (he : Γ ⊢[PRAAx] le one e)
    (raw : Γ ⊢[PRAAx] le (pw d e) (pw H e * pw v (pred e)))
    (large : Γ ⊢[PRAAx] le (pw two (e*b)) v) :
    Γ ⊢[PRAAx] le (pw two b * d) (H*v) := by
  have lift (a : PTm n) := congrAp2 powF (Common.pos_of_one_le he) (.eqRefl a)
  have scale : Γ ⊢[PRAAx] le (pw (pw two b) e) v :=
    le_congr ((pw_pow two b e).eqTrans (congrAp2 powF (mul_comm b e) (.eqRefl two))).eqSymm
      (.eqRefl _) large
  have total : Γ ⊢[PRAAx] pw (H*v) e ≐ v * (pw H e * pw v (pred e)) :=
    (pw_mul_bases H v e).eqTrans ((congrMul (.eqRefl _) ((lift v).eqTrans
      (pw_succ v (pred e)))).eqTrans (by ipra_ring))
  exact Common.pw_le_cancel (le_congr (lift (pw two b * d)) (lift (H*v))
    (le_congr (pw_mul_bases _ _ _).eqSymm total.eqSymm (Common.mul_le_mul scale raw)))

#print axioms dyadic_of_power

end LeanProofs.IPRA.Analysis
