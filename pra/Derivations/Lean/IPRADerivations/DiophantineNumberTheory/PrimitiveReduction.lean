import IPRADerivations.DiophantineNumberTheory.FermatQuartic

/-!
# Primitive reduction

Packet: `flt_ipra`, `sections/foundations.tex`, Lemma `lem:primitive`.

* `dvd_of_pw_dvd_pw_all` gives `dⁿ ∣ zⁿ → d ∣ z` for every positive exponent by applying
  `Coprime.gcd_pow` and injectivity of the power map.
* for a positive solution of `xⁿ + yⁿ = zⁿ` (`n ≥ 1`) and `d = gcd(x, y)`: `d ∣ z` (`prim_dvd`), the
  quotients `x', y', z'` satisfy `x'ⁿ + y'ⁿ = z'ⁿ` (`prim_eq`), are pairwise coprime
  (`prim_xy`, `prim_xz`, `prim_yz`), and `z' ≤ z` (`prim_le`);
* for a positive solution of `x⁴ + y⁴ = z²`: `d² ∣ z` and `x'⁴ + y'⁴ = (z/d²)²` with
  `gcd(x', y') = 1` (`quartic_dvd`, `quartic_eq`).

The proofs factor out powers of the gcd directly. The two quartic identities
`FermatQuartic.alg_np` and `FermatQuartic.alg_np₂` also serve the descent argument.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.PrimitiveReduction

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (q4)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Common (pw_inj pw_zero_base)
export LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_pw_dvd_pw_all)

theorem dvd_of_pw_dvd_pw {d z e : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_hz : Γ ⊢[PRAAx] z ≐ succ (pred z))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] dvd (pw d e) (pw z e)) : Γ ⊢[PRAAx] dvd d z :=
  dvd_of_pw_dvd_pw_all he h

theorem quo_pos {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hd : Γ ⊢[PRAAx] dvd (gcd a b) a) :
    Γ ⊢[PRAAx] quo a (gcd a b) ≐ succ (pred (quo a (gcd a b))) :=
  pos_of_eq_mul ha (factor_of_dvd hd)

/-- A common divisor of `u` and `w` with `uⁿ + vⁿ = wⁿ` divides `v`; so `gcd(u, v) = 1` forces
`gcd(u, w) = 1`. -/
theorem coprime_third_all {u v w e : PTm n} (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (h : Γ ⊢[PRAAx] pw u e + pw v e ≐ pw w e) (huv : Γ ⊢[PRAAx] gcd u v ≐ one) :
    Γ ⊢[PRAAx] gcd u w ≐ one := by
  have d := Gcd.gcd_dvd_all (Γ := Γ) u w
  have dw := Common.pw_dvd_of_dvd e d.andE₂
  have dv := dvd_sub_all (dvd_congr (h.eqSymm.eqTrans (add_comm _ _)) dw) (Common.pw_dvd_of_dvd e d.andE₁)
  exact dvd_antisymm (dvd_congr huv (gcd_greatest_of_dvd d.andE₁ (dvd_of_pw_dvd_pw_all he dv)))
    (dvd_of_multiple (one_mul _).eqSymm)

theorem coprime_third {u v w e : PTm n} (_hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) (_hv : Γ ⊢[PRAAx] v ≐ succ (pred v))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw u e + pw v e ≐ pw w e)
    (huv : Γ ⊢[PRAAx] gcd u v ≐ one) : Γ ⊢[PRAAx] gcd u w ≐ one :=
  coprime_third_all he h huv

/-! ## Fermat's equation -/

section Fermat

variable {x y z e : PTm n}

theorem z_pos (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (_hy : Γ ⊢[PRAAx] y ≐ succ (pred y))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw x e + pw y e ≐ pw z e) :
    Γ ⊢[PRAAx] z ≐ succ (pred z) := by
  refine .orE (zero_or_succ z) ?_ Prf.hyp0
  have hz := h.wk.eqTrans ((congrAp2 powF (.eqRefl e) Prf.hyp0).eqTrans (pw_zero_base he.wk))
  exact succ_ne_zero' _ ((Common.pos_pw hx.wk e).eqSymm.eqTrans (Common.add_eq_zero_left hz))

/-- The gcd of the two summands' bases divides `z`, including at zero. -/
theorem prim_dvd_all (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw x e + pw y e ≐ pw z e) :
    Γ ⊢[PRAAx] dvd (gcd x y) z :=
  have d := Gcd.gcd_dvd_all (Γ := Γ) x y
  dvd_of_pw_dvd_pw_all he (dvd_congr h
    (dvd_add_all (Common.pw_dvd_of_dvd e d.andE₁) (Common.pw_dvd_of_dvd e d.andE₂)))

theorem prim_dvd (_hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (_hy : Γ ⊢[PRAAx] y ≐ succ (pred y))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw x e + pw y e ≐ pw z e) :
    Γ ⊢[PRAAx] dvd (gcd x y) z :=
  prim_dvd_all he h

theorem prim_xy (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (_hy : Γ ⊢[PRAAx] y ≐ succ (pred y)) :
    Γ ⊢[PRAAx] gcd (quo x (gcd x y)) (quo y (gcd x y)) ≐ one :=
  coprime_quotients hx

variable (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (hy : Γ ⊢[PRAAx] y ≐ succ (pred y))
  (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw x e + pw y e ≐ pw z e)
include hx hy he h

/-- The reduced equation `x'ⁿ + y'ⁿ = z'ⁿ`. -/
theorem prim_eq : Γ ⊢[PRAAx] pw (quo x (gcd x y)) e + pw (quo y (gcd x y)) e ≐ pw (quo z (gcd x y)) e := by
  have d := Gcd.gcd_dvd_all (Γ := Γ) x y
  refine Common.mul_cancel_eq (Common.pos_pw (gcd_pos (B := y) hx) e) ?_
  refine (mul_add _ _ _).eqTrans ?_
  exact (congrAdd (Common.pw_factor_of_dvd e d.andE₁).eqSymm
    (Common.pw_factor_of_dvd e d.andE₂).eqSymm).eqTrans
    (h.eqTrans (Common.pw_factor_of_dvd e (prim_dvd hx hy he h)))

theorem prim_xz : Γ ⊢[PRAAx] gcd (quo x (gcd x y)) (quo z (gcd x y)) ≐ one :=
  coprime_third_all he (prim_eq hx hy he h) (prim_xy hx hy)

theorem prim_yz : Γ ⊢[PRAAx] gcd (quo y (gcd x y)) (quo z (gcd x y)) ≐ one :=
  coprime_third_all he ((add_comm _ _).eqTrans (prim_eq hx hy he h)) (Gcd.coprime_symm (prim_xy hx hy))

/-- The reduced right-hand coordinate does not increase. -/
theorem prim_le : Γ ⊢[PRAAx] le (quo z (gcd x y)) z :=
  dvd_le_of_pos (dvd_of_multiple ((factor_of_dvd (prim_dvd hx hy he h)).eqTrans (mul_comm _ _)))
    (z_pos hx hy he h)

end Fermat

/-! ## The quartic `x⁴ + y⁴ = z²` -/

section Quartic

variable {x y z : PTm n}

private theorem quartic_factor (h : Γ ⊢[PRAAx] q4 x + q4 y ≐ z * z) :
    Γ ⊢[PRAAx] z * z ≐ q4 (gcd x y) * (q4 (quo x (gcd x y)) + q4 (quo y (gcd x y))) :=
  have d := Gcd.gcd_dvd_all (Γ := Γ) x y
  FermatQuartic.alg_np h (factor_of_dvd d.andE₁) (factor_of_dvd d.andE₂)

/-- The square of `gcd(x,y)` divides `z`. Neither input needs to be positive. -/
theorem quartic_dvd_all (h : Γ ⊢[PRAAx] q4 x + q4 y ≐ z * z) :
    Γ ⊢[PRAAx] dvd (gcd x y * gcd x y) z :=
  dvd_of_sq_dvd_sq_all (dvd_of_multiple (quartic_factor h))

theorem quartic_dvd (_hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (_hz : Γ ⊢[PRAAx] z ≐ succ (pred z))
    (h : Γ ⊢[PRAAx] q4 x + q4 y ≐ z * z) : Γ ⊢[PRAAx] dvd (gcd x y * gcd x y) z :=
  quartic_dvd_all h

/-- The reduced quartic `x'⁴ + y'⁴ = (z/d²)²`, with `gcd(x', y') = 1` by `prim_xy`. -/
theorem quartic_eq (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (_hy : Γ ⊢[PRAAx] y ≐ succ (pred y))
    (_hz : Γ ⊢[PRAAx] z ≐ succ (pred z)) (h : Γ ⊢[PRAAx] q4 x + q4 y ≐ z * z) :
    Γ ⊢[PRAAx] q4 (quo x (gcd x y)) + q4 (quo y (gcd x y)) ≐
      quo z (gcd x y * gcd x y) * quo z (gcd x y * gcd x y) :=
  have hg := gcd_pos (B := y) hx
  have hgg := Common.pos_mul hg hg
  Common.mul_cancel_eq (Common.pos_mul hgg hgg)
    (FermatQuartic.alg_np₂ (quartic_factor h) (factor_of_dvd (quartic_dvd_all h)))

end Quartic

end LeanProofs.IPRA.DiophantineNumberTheory.PrimitiveReduction
