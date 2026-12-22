import IPRADerivations.Core.IntOrder

/-!
# The ℓ¹ norm of a Gaussian integer

The real and imaginary coordinates may be any signed pairs. We prove the
triangle and product bounds once at this level. They apply both to coded
complex numbers and to the cyclic product of four natural coefficients
evaluated at `i`. No sign or normalization condition is needed.
-/

namespace LeanProofs.IPRA.Algebra.GaussianNorm

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_mul zabs_neg zabs_ofNat zabs_tri)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem gauss_ring_swap (a b c d : PTm k) : Γ ⊢[PRAAx] a + b + c + d ≐ (a + c) + (b + d) :=
  (congrAdd (add_right_comm a b c) (.eqRefl d)).eqTrans (add_assoc (a + c) b d)

theorem gauss_ring_assoc4 (a b c d : PTm k) : Γ ⊢[PRAAx] a + b + c + d ≐ (a + b) + (c + d) :=
  add_assoc (a + b) c d

theorem gauss_ring_norm (A B C D : PTm k) :
    Γ ⊢[PRAAx] (A * C + B * D) + (A * D + B * C) ≐ (A + B) * (C + D) := by ipra_ring

theorem gauss_ring_dist (F X Y : PTm k) : Γ ⊢[PRAAx] F * X + F * Y ≐ F * (X + Y) :=
  (mul_add F X Y).eqSymm

/-- Distribute two scalar factors over a four-term dot product. -/
theorem gauss_ring_sep (F G A0 B0 A1 B1 A2 B2 A3 B3 : PTm k) :
    Γ ⊢[PRAAx] (F * G) * (A0 * B0 + A1 * B1 + A2 * B2 + A3 * B3) ≐
      (F * A0) * (G * B0) + (F * A1) * (G * B1) + (F * A2) * (G * B2) + (F * A3) * (G * B3) := by ipra_ring

/-- Combine the positive and negative parts of a four-term cyclic convolution. -/
theorem gauss_ring_mul (P0 P1 P2 P3 M0 M1 M2 M3 G0 G1 G2 G3 H0 H1 H2 H3 : PTm k) :
    Γ ⊢[PRAAx] ((P0 * G0 + P1 * G3 + P2 * G2 + P3 * G1) + (M0 * H0 + M1 * H3 + M2 * H2 + M3 * H1)) +
        ((P0 * H2 + P1 * H1 + P2 * H0 + P3 * H3) + (M0 * G2 + M1 * G1 + M2 * G0 + M3 * G3)) ≐
      (P0 + M2) * (G0 + H2) + (P1 + M3) * (G3 + H1) + (P2 + M0) * (G2 + H0) + (P3 + M1) * (G1 + H3) := by
  ipra_ring

/-- Add two bounds and collect the contributions of each summand. -/
theorem add_component_bounds {x y a b c d : PTm k}
    (hx : Γ ⊢[PRAAx] le x (a + c)) (hy : Γ ⊢[PRAAx] le y (b + d)) :
    Γ ⊢[PRAAx] le (x + y) ((a + b) + (c + d)) :=
  le_congr (.eqRefl _) ((gauss_ring_assoc4 _ _ _ _).eqSymm.eqTrans (gauss_ring_swap _ _ _ _))
    (Common.add_le_add hx hy)

/-- The triangle inequality for any representation of the component sums. -/
theorem norm_add_le (a b c d r i : ZT k)
    (hr : ZT.toZ Γ r = ZT.toZ Γ a + ZT.toZ Γ c)
    (hi : ZT.toZ Γ i = ZT.toZ Γ b + ZT.toZ Γ d) :
    Γ ⊢[PRAAx] le (zabs r + zabs i) ((zabs a + zabs b) + (zabs c + zabs d)) :=
  add_component_bounds (zabs_tri (u := a) (v := c) (w := r) hr) (zabs_tri (u := b) (v := d) (w := i) hi)

/-- The product bound for any representation of `(a + bi)(c + di)`. -/
theorem norm_mul_le (a b c d r i : ZT k)
    (hr : ZT.toZ Γ r = ZT.toZ Γ a * ZT.toZ Γ c - ZT.toZ Γ b * ZT.toZ Γ d)
    (hi : ZT.toZ Γ i = ZT.toZ Γ a * ZT.toZ Γ d + ZT.toZ Γ b * ZT.toZ Γ c) :
    Γ ⊢[PRAAx] le (zabs r + zabs i) ((zabs a + zabs b) * (zabs c + zabs d)) := by
  have re := zabs_tri (Γ := Γ) (u := a * c) (v := -(b * d)) (w := r)
    (by simp only [hr, ZT.toZ_mul, ZT.toZ_neg, sub_eq_add_neg])
  have im := zabs_tri (Γ := Γ) (u := a * d) (v := b * c) (w := i)
    (by simp only [hi, ZT.toZ_mul])
  have re' := le_congr (.eqRefl _)
    (congrAdd (zabs_mul _ _) ((zabs_neg _).eqTrans (zabs_mul _ _))) re
  have im' := le_congr (.eqRefl _) (congrAdd (zabs_mul _ _) (zabs_mul _ _)) im
  exact le_congr (.eqRefl _) (gauss_ring_norm _ _ _ _) (Common.add_le_add re' im')

/-- `|z|₁ = |z₀ − z₂| + |z₁ − z₃|` for the Gaussian value `Σ z_k i^k`. -/
abbrev gnorm (z0 z1 z2 z3 : PTm k) : PTm k := absd z0 z2 + absd z1 z3

/-- Submultiplicativity for the cyclic product `P_k = Σ_{a+b≡k} z_a w_b`. -/
theorem gauss_mul_le (z0 z1 z2 z3 w0 w1 w2 w3 : PTm k) :
    Γ ⊢[PRAAx] le (gnorm (z0 * w0 + z1 * w3 + z2 * w2 + z3 * w1) (z0 * w1 + z1 * w0 + z2 * w3 + z3 * w2)
        (z0 * w2 + z1 * w1 + z2 * w0 + z3 * w3) (z0 * w3 + z1 * w2 + z2 * w1 + z3 * w0))
      (gnorm z0 z1 z2 z3 * gnorm w0 w1 w2 w3) :=
  norm_mul_le ⟨z0, z2⟩ ⟨z1, z3⟩ ⟨w0, w2⟩ ⟨w1, w3⟩
    ⟨z0 * w0 + z1 * w3 + z2 * w2 + z3 * w1, z0 * w2 + z1 * w1 + z2 * w0 + z3 * w3⟩
    ⟨z0 * w1 + z1 * w0 + z2 * w3 + z3 * w2, z0 * w3 + z1 * w2 + z2 * w1 + z3 * w0⟩
    (by ipra_close) (by ipra_close)

/-- Apply the triangle inequality to `z` and `c − z`. -/
theorem gauss_one_le (c z0 z1 z2 z3 : PTm k) :
    Γ ⊢[PRAAx] le c (gnorm z0 z1 z2 z3 + gnorm (c + z2) z3 z0 z1) :=
  le_congr ((congrAdd (zabs_ofNat c) (zabs_ofNat zero)).eqTrans (add_zero c)) (.eqRefl _)
    (norm_add_le ⟨z0, z2⟩ ⟨z1, z3⟩ ⟨c + z2, z0⟩ ⟨z3, z1⟩ (ZT.ofNat c) (ZT.ofNat zero)
      (by ipra_close) (by ipra_close))

/-- The sum of the four nonnegative coefficients bounds the norm. -/
theorem norm_le_sum (a0 a1 a2 a3 : PTm k) :
    Γ ⊢[PRAAx] le (gnorm a0 a1 a2 a3) (a0 + a1 + a2 + a3) :=
  le_congr (.eqRefl _) (gauss_ring_swap a0 a1 a2 a3).eqSymm
    (Common.add_le_add (Common.add_le_add (Common.monus_le_self a0 a2) (Common.monus_le_self a2 a0))
      (Common.add_le_add (Common.monus_le_self a1 a3) (Common.monus_le_self a3 a1)))

/-- `|a₀ − a₂| + |a₁ − a₃| ≤ 1` when `a₀ + a₁ + a₂ + a₃ ≤ 1`. -/
theorem gauss_weight_le {a0 a1 a2 a3 : PTm k} (h : Γ ⊢[PRAAx] le (a0 + a1 + a2 + a3) (succ zero)) :
    Γ ⊢[PRAAx] le (absd a0 a2 + absd a1 a3) (succ zero) :=
  le_trans (norm_le_sum _ _ _ _) h

end LeanProofs.IPRA.Algebra.GaussianNorm
