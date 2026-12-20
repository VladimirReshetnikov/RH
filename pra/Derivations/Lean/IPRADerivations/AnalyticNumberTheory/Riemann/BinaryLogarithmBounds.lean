import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds

/-! # Binary logarithm bounds for arbitrary terms

The compiled floor logarithm has a strict upper bound even at zero.
Comparing products with powers of two gives additive bounds on their
logarithms, with a factor of two accounting for the rounding error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (logCode)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The binary logarithm at a positive or a zero argument -/

theorem blog_of_zero {x : PTm k} (h : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] blog x ≐ zero :=
  (congrAp1 logCode h).eqTrans blog_zero

theorem blog_le_of_succ {x q : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ q) :
    Γ ⊢[PRAAx] le (pw (num 2) (blog x)) x :=
  le_congr (congrAp2 powF (congrAp1 logCode h).eqSymm (.eqRefl _)) h.eqSymm (blog_le q)

theorem lt_blog_of_succ {x q : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ q) :
    Γ ⊢[PRAAx] lt x (pw (num 2) (succ (blog x))) :=
  lt_congr h.eqSymm (congrAp2 powF (congrSucc (congrAp1 logCode h).eqSymm) (.eqRefl _)) (lt_blog q)

/-- The strict upper bound for the binary logarithm also holds at zero. -/
theorem lt_blog_all (x : PTm k) : Γ ⊢[PRAAx] lt x (pw (num 2) (succ (blog x))) :=
  .orE (zero_or_succ x) (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (pw_one_le le_one_two _))
    (lt_blog_of_succ Prf.hyp0)

/-- For a positive input the floor logarithm gives a dyadic lower bound. -/
theorem pw_blog_le {x : PTm k} (h : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw (num 2) (blog x)) x :=
  blog_le_of_succ (Common.pos_of_one_le h)

/-- Any power of two below the input bounds its binary logarithm from below. -/
theorem le_blog_of_pw_le {E x : PTm k} (h : Γ ⊢[PRAAx] le (pw (num 2) E) x) :
    Γ ⊢[PRAAx] le E (blog x) :=
  le_of_pw_two_lt_succ (lt_of_le_of_lt h (lt_blog_all x))

/-- `x ≥ 2` gives `b(x) ≥ 1`. -/
theorem one_le_blog_of_two_le {x : PTm k} (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (succ zero) (blog x) :=
  le_blog_of_pw_le (le_congr (pw_one (num 2)).eqSymm (.eqRefl _) hx)

theorem exp_forward (b P : PTm k) :
    Γ ⊢[PRAAx] succ (succ ((b + b) + P)) ≐ (succ b + succ b) + P := by
  ipra_ring

/-! ## From ratio bounds to bit bounds -/

private theorem dyadic_product_le {L R a b P : PTm k}
    (hL : Γ ⊢[PRAAx] le (pw (num 2) a) L)
    (h : Γ ⊢[PRAAx] le L (R * pw (num 2) P))
    (hR : Γ ⊢[PRAAx] lt R (pw (num 2) (succ b))) :
    Γ ⊢[PRAAx] le a (b + P) := by
  have hlt := lt_of_le_of_lt (le_trans hL h)
    (Order.mul_lt_mul_right (pw_one_le le_one_two P) hR)
  have e := (congrAp2 powF (succ_add (Γ := Γ) b P).eqSymm (.eqRefl (num 2))).eqTrans (pw_add _ _ _)
  exact le_of_pw_two_lt_succ (lt_congr (.eqRefl _) e.eqSymm hlt)

/-- `2·A₂ ≤ A₁²·2^P` gives `b(A₂) ≤ 2 b(A₁) + P`. -/
theorem bits_forward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (num 2 * A₂) ((A₁ * A₁) * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₂) ((blog A₁ + blog A₁) + P) := by
  have eR : Γ ⊢[PRAAx] succ (succ (blog A₁ + blog A₁)) ≐ succ (blog A₁) + succ (blog A₁) := by
    ipra_ring
  ipra_rcases zero_or_succ A₂ as hA₂ | hA₂ with [h, eR]
  · exact Common.le_of_eq_zero (blog_of_zero hA₂)
  have hL := le_congr ((pw_succ (num 2) (blog A₂)).eqTrans (mul_comm _ _)).eqSymm
    (.eqRefl _) (mul_le_mul_left (num 2) (blog_le_of_succ hA₂))
  have hR := lt_congr (.eqRefl _)
    ((congrAp2 powF eR (.eqRefl (num 2))).eqTrans (pw_add _ _ _)).eqSymm
    (Common.sq_lt_sq (lt_blog_all A₁))
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (succ_add _ _) (dyadic_product_le hL h hR))

/-- `A₁² ≤ A₂·2^P` gives `2 b(A₁) ≤ b(A₂) + P`. -/
theorem bits_backward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (A₁ * A₁) (A₂ * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₁ + blog A₁) (blog A₂ + P) := by
  ipra_rcases zero_or_succ A₁ as hA₁ | hA₁ with [h]
  · have e := blog_of_zero hA₁
    exact Common.le_of_eq_zero ((congrAdd e e).eqTrans (zero_add zero))
  have hU := blog_le_of_succ hA₁
  have hL := le_congr (pw_add _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul hU hU)
  exact dyadic_product_le hL h (lt_blog_all A₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
