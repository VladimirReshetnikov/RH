import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Generator

/-! Pack the k-th roots of unity into k indices. If j is the
distance from x to one under the generator, then k j is a
multiple of the group order. The exact quotient recovers j. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logarithm (p d H x : PTm n) := distance p d H (maximal p d H) x

def rootIndex (p d H k x : PTm n) := quo (k*logarithm p d H x) (exponent p d H)

ipra_subst logarithm
ipra_subst rootIndex [quo,subst_ap2]

variable {p d H x y k : PTm n}

theorem root_index_lt (h : Γ ⊢[PRAAx] valid p d H) (hk : Γ ⊢[PRAAx] le one k) (x : PTm n) :
    Γ ⊢[PRAAx] lt (rootIndex p d H k x) k :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le (exponent_pos p d H))
    (lt_congr (.eqRefl _) (mul_comm _ _) (Order.mul_lt_mul_left hk (distance_lt h (maximal p d H) x)))

theorem log_product (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x) :
    Γ ⊢[PRAAx] mul p d H x (power p d H (maximal p d H) (logarithm p d H x)) ≐ one :=
  (arrive h _ _).eqTrans (single_orbit h hx)

theorem root_index_exact (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x)
    (u : Γ ⊢[PRAAx] power p d H x k ≐ one) :
    Γ ⊢[PRAAx] k*logarithm p d H x ≐ exponent p d H*rootIndex p d H k x := by
  refine eq_of_dvd' (Common.pos_of_one_le (exponent_pos p d H)) (divisible h (maximal_mem h) ?_)
  have t := power_product h hx.andE₁ (power_lt h (maximal p d H) (logarithm p d H x)) k
  ipra_rw [log_product h hx,one_power h,u,left_one h (power_lt h _ _)] at t using [subst_mul,subst_power]
  ipra_rw [mul_comm k _,power_mul h (maximal_mem h).andE₁] using [subst_power]
  exact t.eqSymm

theorem root_index_injective (h : Γ ⊢[PRAAx] valid p d H) (hk : Γ ⊢[PRAAx] le one k)
    (hx : Γ ⊢[PRAAx] member p d x) (hy : Γ ⊢[PRAAx] member p d y)
    (u : Γ ⊢[PRAAx] power p d H x k ≐ one) (v : Γ ⊢[PRAAx] power p d H y k ≐ one)
    (t : Γ ⊢[PRAAx] rootIndex p d H k x ≐ rootIndex p d H k y) : Γ ⊢[PRAAx] x ≐ y := by
  refine recover h (maximal_mem h) hx.andE₁ hy.andE₁
    ((single_orbit h hx).eqTrans (single_orbit h hy).eqSymm) ?_
  exact Common.mul_cancel_eq (Common.pos_of_one_le hk) ((root_index_exact h hx u).eqTrans
    ((congrMul (.eqRefl _) t).eqTrans (root_index_exact h hy v).eqSymm))

#print axioms root_index_lt
#print axioms root_index_exact
#print axioms root_index_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
