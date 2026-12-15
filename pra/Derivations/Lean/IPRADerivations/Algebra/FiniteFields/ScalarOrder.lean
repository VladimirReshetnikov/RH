import IPRADerivations.Algebra.FiniteFields.Words.OrderRoot
import IPRADerivations.Algebra.FiniteFields.Words.Constants
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.InversePowers

/-! Read the order of a constant field word as a test on natural powers.
The same test holds for any inverse of the constant modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a b m : PTm n}

theorem power_residue (h : Γ ⊢[PRAAx] valid p d H) (x i : PTm n) :
    Γ ⊢[PRAAx] power p d H (rem x p) i ≐ rem (pw x i) p := by
  ipra_induct i using [subst_power,pw,rem]
  · ipra_rw [initial,pw_zero] using [subst_power]
    exact (Division.div_mod_of_lt (Common.pos_of_one_le (pos h))
      (show Γ ⊢[PRAAx] lt one p from base h)).andE₂.eqSymm
  · ipra_step [ih] with [h] using [subst_power,subst_valid,pw,rem]
    have u := Common.pos_of_one_le (pos h)
    ipra_rw [advance,ih,scalar_product h (rem_lt _ _ (pos h)) (rem_lt _ _ (pos h)),pw_succ]
      using [subst_mul]
    exact rem_mul_congr u (rem_rem' _ u) (rem_rem' _ u)

theorem inverse_order_test (h : Γ ⊢[PRAAx] valid p d H)
    (per : Γ ⊢[PRAAx] order p d H (rem b p) ≐ m)
    (inv : Γ ⊢[PRAAx] rem (a*b) p ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ zero) ⟶
      neg (rem (pw (Syn.shift a) (var 0)) (Syn.shift p) ≐ one)) := by
  ipra_enter [small,ne,hit] with [h,per,inv] using [subst_valid,subst_order,pw,rem]
  have eq := AnalyticNumberTheory.ModularArithmetic.inverse_power_one (base h) inv hit
  exact (proper_power per small ne).impE ((power_residue h _ _).eqTrans eq)

theorem group_size (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] size p d ≐ pred (pw p d) := by
  have r := Common.pos_of_one_le (pw_one_le (pos h) d)
  ipra_lc natEq r - natEq (cardinality h)

theorem prime_size (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] size p one ≐ pred p :=
  (group_size (linear h)).eqTrans (congrPred (pw_one_eq p))

#print axioms group_size
#print axioms power_residue
#print axioms inverse_order_test
#print axioms prime_size

end LeanProofs.IPRA.Algebra.FiniteFields
