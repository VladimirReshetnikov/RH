import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveFrobenius
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLog

/-! # Separating powers of a primitive residue

When q − 1 = h M the first M powers of g^h are distinct modulo q.
The polynomial (X + (q − 1) a)^(q − 1) vanishes at a and takes the
value one at each of the other powers. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M u i : PTm n}

theorem primitive_step_unique (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M)
    (eq : Γ ⊢[PRAAx] rem (pw (primitiveSeed q) (h*u)) q ≐ rem (pw (primitiveSeed q) (h*i)) q) :
    Γ ⊢[PRAAx] u ≐ i :=
  Common.mul_cancel_eq (Common.pos_of_one_le hh) (primitive_index_unique hq
    (lt_congr (.eqRefl _) level.eqSymm (Order.mul_lt_mul_left hh hu))
    (lt_congr (.eqRefl _) level.eqSymm (Order.mul_lt_mul_left hh hi)) eq)

theorem selector_zero (a : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (pw (a + pred q*a) (pred q)) q ≐ rem zero q := by
  have multiple := (add_comm a (pred q*a)).eqTrans ((succ_mul (pred q) a).eqSymm.eqTrans
    (congrMul (prime_eq_succ_pred hq).eqSymm (.eqRefl a)))
  have d := dvd_trans_all (Common.dvd_pw q (Common.one_le_pred hq.andE₁))
    (Common.pw_dvd_of_dvd (pred q) (dvd_of_multiple multiple))
  exact d.eqTrans (rem_zero q).eqSymm

theorem selector_one (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M) (ne : Γ ⊢[PRAAx] neg (u ≐ i)) :
    Γ ⊢[PRAAx] rem (pw (pw (primitiveSeed q) (h*u) +
      pred q * pw (primitiveSeed q) (h*i)) (pred q)) q ≐ rem one q := by
  refine RSA.fermat_unit_at hq (.impI (ne.wk.impE ?_))
  exact primitive_step_unique hq.wk hh.wk level.wk hu.wk hi.wk
    (rem_eq_of_dvd_opposite _ _ _ (le_trans Common.one_le_two hq.andE₁.wk) .hyp0)

#print axioms primitive_step_unique
#print axioms selector_zero
#print axioms selector_one

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
