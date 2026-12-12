import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Geom
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Exponent

/-! At any nonidentity root of unity the geometric sum
vanishes. In contrast the common exponent is a unit in
the prime field, as it divides p^d − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a k : PTm n}

theorem geom_vanishes (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (ne : Γ ⊢[PRAAx] neg (a ≐ one)) (e : Γ ⊢[PRAAx] power p d H a k ≐ one) :
    Γ ⊢[PRAAx] geom p d H a k ≐ zero := by
  have u := (geom_head h a k).eqSymm.eqTrans (geom_succ _ _ _ _ _)
  ipra_rw [e,swap h one _,comm h a _] at u using [subst_plus]
  have t := geom_lt h a k
  have f := cancel_plus h (bound h _ _) t u
  ipra_cases (eq_or_ne (geom p d H a k) zero) as [z,nz] with [h,ha,ne,t,f]
  · exact z
  · exact .botE _ (ne.impE (cancel h (.andI t nz) ha (identity h).andE₁
      (f.eqTrans (right_one h t).eqSymm)))

theorem characteristic (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] neg (rem (exponent p d H) p ≐ zero) := by
  ipra_enter [bad] with [h]
  have hp := Common.pos_of_one_le (pos h)
  have a := dvd_trans' hp (Common.pos_of_one_le (order_pos p d H (maximal p d H)))
    bad (order_dvd h (maximal_mem h))
  refine (ValuationMul.not_dvd_one (base h)).impE (dvd_sub' hp ?_ a)
  unfold dvd
  ipra_rw [(cardinality h).eqSymm,Common.pos_of_one_le h.andE₂.andE₁,pw_succ] using [rem,subst_ap2]
  exact dvd_of_eq' hp (mul_comm _ _)

theorem geom_fixed (h : Γ ⊢[PRAAx] valid p d H) {i : PTm n}
    (hi : Γ ⊢[PRAAx] le one i) (small : Γ ⊢[PRAAx] lt i (exponent p d H)) :
    Γ ⊢[PRAAx] geom p d H (power p d H (maximal p d H) i) (exponent p d H) ≐ zero := by
  have m := power_mem h (maximal_mem h) i
  refine geom_vanishes h m.andE₁ ?_ (common_return h m)
  ipra_enter [bad] with [hi,small]
  exact le_lt_absurd _ (minimal _ _ _ _ _ hi bad) small

#print axioms geom_vanishes
#print axioms characteristic
#print axioms geom_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
