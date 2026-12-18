import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.Pairing
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! # Natural powers and dyadic bounds for finite products

A common exponential factor per row is paid once at the sum
of the exponents. A comparison may also be made after raising
both products to a common positive power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PowerProducts

open_ipra
open RationalNonnegativePowerOrder (natural_power_order_reflect)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- If `f(i, x) ≤ g(i, y) · C^{e(i, w)}` for `i < N`, then `Π_{i<N} f ≤ (Π_{i<N} g) · C^{Σ_{i<N} e}`. -/
theorem prod_le_prod_pw (f g e : PTm 2) (x y w C N : PTm k)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y * pw C (ap2 (sumF e) N w)) := by
  refine le_congr (Common.pw_one _) (congrMul (Common.pw_one _) (.eqRefl _))
    (prod_pow_le_bound f g e x y w C (succ zero) N (.allI (.impI ?_)))
  rw [show Syn.shift (succ (zero : PTm k)) = succ zero by simp [Syn.shift]]
  exact le_congr (Common.pw_one _).eqSymm (congrMul (Common.pw_one _).eqSymm (.eqRefl _))
    (.impE h.allOpen.wk Prf.hyp0)

theorem pw_three_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 3) ≐ a * a * a :=
  (pw_succ a two).eqTrans
    (congrMul ((pw_succ a one).eqTrans (congrMul (pw_one a) (.eqRefl a))) (.eqRefl a))

theorem pw_succ_three_expand (a : PTm k) :
    Γ ⊢[PRAAx] pw (succ a) (num 3) ≐ a * a * a + num 3 * a * a + num 3 * a + one :=
  (pw_three_eq _).eqTrans (by ipra_ring)

theorem shift_pw_num (a : ℕ) (B : PTm k) : Syn.shift (pw (num a) B) = pw (num a) (Syn.shift B) := by
  simp only [Syn.shift, pw, subst_ap2, PTm.subst_num]

theorem rearr_two (c L A B : PTm k) : Γ ⊢[PRAAx] c * (L * A) * B ≐ L * (A * B * c) := by
  ipra_ring

/-- `⌊√(2x)⌋ ≤ 2⌊√x⌋ + 1`. -/
theorem root_double_le (x : PTm k) : Γ ⊢[PRAAx] le (isqrt (num 2 * x)) (num 2 * isqrt x + num 1) := by
  have h1 : Γ ⊢[PRAAx] le (isqrt (num 2 * x) * isqrt (num 2 * x)) (num 2 * x) := isqrt_le _
  have h2 : Γ ⊢[PRAAx] lt x ((isqrt x + succ zero) * (isqrt x + succ zero)) := lt_isqrt_succ_sq x
  have h3 : Γ ⊢[PRAAx] le (isqrt (num 2 * x) * isqrt (num 2 * x))
      ((num 2 * isqrt x + num 1) * (num 2 * isqrt x + num 1)) := by
    ipra_le sl h1 + 2 * sl h2 + 2 * 𝔞 (isqrt x) ^ 2 + 1
  exact Common.le_of_sq_le h3

theorem lt_of_pw_lt {x y D : PTm k}
    (h : Γ ⊢[PRAAx] lt (pw x D) (pw y D)) : Γ ⊢[PRAAx] lt x y :=
  .orE (lt_or_le x y) Prf.hyp0 (le_lt_absurd _ (pw_le_pw D Prf.hyp0) h.wk)

/-- Clear the common positive power in a raw ratio certified by dyadic weights. -/
theorem ratio_of_weight_bounds {D X Y low high R : PTm k}
    (hD : Γ ⊢[PRAAx] le (succ zero) D) (hX : Γ ⊢[PRAAx] le (pw X D) (pw (num 2) high))
    (hY : Γ ⊢[PRAAx] le (pw (num 2) low) (pw Y D))
    (hgap : Γ ⊢[PRAAx] le high (low + R * D)) : Γ ⊢[PRAAx] le X (Y * pw (num 2) R) := by
  refine natural_power_order_reflect _ _ _ hD (le_trans hX (le_trans (pw_le_pw_exp Common.one_le_two hgap) ?_))
  have e := (pw_mul_bases (Γ := Γ) Y (pw (num 2) R) D).eqTrans
    (congrMul (.eqRefl _) (pw_pow (num 2) R D))
  exact le_congr (pw_add (num 2) low (R * D)).eqSymm e.eqSymm (mul_le_mul_right _ hY)

#print axioms prod_le_prod_pw
#print axioms root_double_le
#print axioms ratio_of_weight_bounds

end LeanProofs.IPRA.Analysis.PowerProducts
