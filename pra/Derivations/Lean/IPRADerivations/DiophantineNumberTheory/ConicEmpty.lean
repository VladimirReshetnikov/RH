import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Geometry.PlatonicSolids
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.LogicTactics

/-!
# An empty conic detected by a prime-power obstruction

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Section `sec:conics`, "An empty conic detected by
a prime-power obstruction": the conic `X² + Y² = 3Z²` has no rational projective point. "The only square residues
modulo `3` are `0` and `1`, so `x² + y² ≡ 0 (mod 3)` forces `3 ∣ x` and `3 ∣ y`. Write `x = 3u`, `y = 3v` and
cancel `3` ... to obtain `z² = 3(u² + v²)`. The same square-residue table gives `3 ∣ z`, contradicting
primitivity. Every step is a finite divisibility calculation."

Squares do not see signs, so natural coordinates suffice.

* `sq_res`: the square-residue table: `3 ∣ x` and `x² ≡ 0`, or `x² ≡ 1 (mod 3)`;
* `sum_sq_dvd`: `x² + y² = 3w` gives `3 ∣ x` and `3 ∣ y`;
* `empty_conic`: `x² + y² = 3z²` gives `3 ∣ x`, `3 ∣ y`, `3 ∣ z`;
* `no_primitive`: no solution has `gcd(gcd(x, y), z) = 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.ConicEmpty

open_ipra exports
open LeanProofs.IPRA.Geometry.PlatonicSolids (lt_three_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_lt_three : Γ ⊢[PRAAx] lt (num 1) (num 3) := by ipra_le!

theorem two_lt_three : Γ ⊢[PRAAx] lt (num 2) (num 3) := by ipra_le!

theorem three_pos : Γ ⊢[PRAAx] num 3 ≐ succ (pred (num 3)) := by ipra_pos

/-- The square-residue table modulo `3`. -/
theorem sq_res (x : PTm n) :
    Γ ⊢[PRAAx] (dvd (num 3) x ⋏ rem (x * x) (num 3) ≐ zero) ⋎ (rem (x * x) (num 3) ≐ num 1) := by
  have d := div_mod (Γ := Γ) x (num 2)
  let q := quo x (num 2).succ
  ipra_rcases (lt_three_cases d.andE₂) as h0 | h1 | h2 with *
  · exact .orI₁ (.andI h0 (div_mod_unique (K' := num 2) (q := num 3 * q * q) (by ipra_alg using [q]) (zero_lt_succ _)).andE₂)
  · exact .orI₂ (div_mod_unique (K' := num 2) (q := num 3 * q * q + num 2 * q) (by ipra_alg using [q]) one_lt_three).andE₂
  · exact .orI₂ (div_mod_unique (K' := num 2) (q := num 3 * q * q + num 4 * q + num 1)
      (by ipra_alg using [q]) one_lt_three).andE₂

/-- A nonzero residue `S c < 3` contradicts `x² + y² = 3w`. -/
theorem residue_absurd {x y w Qx Qy c : PTm n} (h : Γ ⊢[PRAAx] x * x + y * y ≐ num 3 * w)
    (hq : Γ ⊢[PRAAx] x * x + y * y ≐ num 3 * (Qx + Qy) + succ c) (hc : Γ ⊢[PRAAx] lt (succ c) (num 3)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h0 : Γ ⊢[PRAAx] num 3 * w ≐ num 3 * w + zero := (add_zero _).eqSymm
  have u := euclid_unique (K := num 3) ((hq.eqSymm.eqTrans h).eqTrans h0) hc (zero_lt_succ (num 2))
  exact succ_ne_zero u.andE₂

/-- Adding the residues: `x² + y² = 3(⌊x²/3⌋ + ⌊y²/3⌋) + (r_x + r_y)`. -/
theorem sum_residue {Δ : List (Fm PTm n)} {x y rx ry c : PTm n} (hrx : Δ ⊢[PRAAx] rem (x * x) (num 3) ≐ rx)
    (hry : Δ ⊢[PRAAx] rem (y * y) (num 3) ≐ ry) (hc : Δ ⊢[PRAAx] rx + ry ≐ succ c) :
    Δ ⊢[PRAAx] x * x + y * y ≐ num 3 * (quo (x * x) (num 3) + quo (y * y) (num 3)) + succ c := by
  have _ := (div_mod (Γ := Δ) (x * x) (num 2)).andE₁
  have _ := (div_mod (Γ := Δ) (y * y) (num 2)).andE₁
  ipra_alg using [num]

/-- `x² + y² = 3w` gives `3 ∣ x` and `3 ∣ y`. -/
theorem sum_sq_dvd {x y w : PTm n} (h : Γ ⊢[PRAAx] x * x + y * y ≐ num 3 * w) :
    Γ ⊢[PRAAx] dvd (num 3) x ⋏ dvd (num 3) y := by
  ipra_rcases (sq_res x) as ⟨hx3, hrx⟩ | hrx with * <;>
    ipra_rcases (sq_res y) as ⟨hy3, hry⟩ | hry with *
  · exact .andI hx3 hy3
  · exact .botE _ (residue_absurd h (sum_residue (c := zero) hrx hry (by ipra_alg)) one_lt_three)
  · exact .botE _ (residue_absurd h (sum_residue (c := zero) hrx hry (by ipra_alg)) one_lt_three)
  · exact .botE _ (residue_absurd h (sum_residue (c := num 1) hrx hry (by ipra_alg)) two_lt_three)

/-- `x² + y² = 3z²` gives `3 ∣ x`, `3 ∣ y` and `3 ∣ z`. -/
theorem empty_conic {x y z : PTm n} (h : Γ ⊢[PRAAx] x * x + y * y ≐ num 3 * (z * z)) :
    Γ ⊢[PRAAx] dvd (num 3) x ⋏ (dvd (num 3) y ⋏ dvd (num 3) z) := by
  ipra_rcases (sum_sq_dvd h) as ⟨hx, hy⟩
  have _ := eq_of_dvd (d' := num 2) hx
  have _ := eq_of_dvd (d' := num 2) hy
  have hz' : Γ ⊢[PRAAx] z * z + zero * zero ≐
      num 3 * (quo x (num 2).succ * quo x (num 2).succ + quo y (num 2).succ * quo y (num 2).succ) := by
    ipra_cancel (num 3) using [num]
  exact .andI hx (.andI hy (sum_sq_dvd hz').andE₁)

/-- No solution of `x² + y² = 3z²` is primitive. -/
theorem no_primitive {x y z : PTm n} (h : Γ ⊢[PRAAx] x * x + y * y ≐ num 3 * (z * z))
    (hp : Γ ⊢[PRAAx] gcd (gcd x y) z ≐ one) : Γ ⊢[PRAAx] Fm.bot := by
  ipra_rcases (empty_conic h) as ⟨hx, hy, hz⟩
  have g1 := gcd_greatest' three_pos hx hy
  have g2 := gcd_greatest' three_pos g1 hz
  have r1 : Γ ⊢[PRAAx] rem one (num 3) ≐ num 1 :=
    (div_mod_unique (K' := num 2) (q := zero) (by ipra_alg using [num]) one_lt_three).andE₂
  exact succ_ne_zero (r1.eqSymm.eqTrans (dvd_congr hp g2))

end LeanProofs.IPRA.DiophantineNumberTheory.ConicEmpty
