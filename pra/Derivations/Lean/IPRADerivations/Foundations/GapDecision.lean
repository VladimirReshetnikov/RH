import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.OrderCertificates

/-!
# Exactness from a gap

Packet: `foundations/ipra_kernel_finite_use_framework_2026-11-15`, Theorem `thm:gap` (Gap decision):
if `z = 0 ∨ |z| ≥ δ` and `|q − z| < δ/3`, then the decidable test `|q| < δ/2` tells the two
branches apart.

The statement is homogeneous in `z, q, δ`, so after multiplying by a common denominator the
rationals become integers: `z, q` are integer terms (`ZT`) and `δ` is a natural-number term. The
absolute value of an integer term is the natural-number term `|u| = ad u⁺ u⁻`. The hypothesis
`|q − z| < δ/3` reads `3 |q − z| < δ`, and the test `|q| < δ/2` reads `2 |q| < δ`.

* `gap_zero`: `z = 0` gives `2 |q| < δ` (the packet's `|q| < δ/3 < δ/2`);
* `gap_far`: `|z| ≥ δ` gives `δ < 2 |q|` (the reverse triangle inequality,
  `|q| ≥ |z| − |q − z| > 2δ/3 > δ/2`);
* `gap_decide`: under the disjunction, `z = 0` holds exactly when `2 |q| < δ`.
-/

namespace LeanProofs.IPRA.Foundations.GapDecision

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {z q : ZT n} {δ : PTm n}

/-- The branch `z = 0`: `3 |q − z| < δ` gives `2 |q| < δ`. -/
theorem gap_zero (hz : Γ ⊢[PRAAx] ZT.eq z (ZT.natLit 0)) (hq : Γ ⊢[PRAAx] lt (num 3 * zabs (q - z)) δ) :
    Γ ⊢[PRAAx] lt (two * zabs q) δ := by
  have z0 := ZT.toZ_eq hz
  ipra_le sl hq + 𝔞 (zabs (q - z)) with
    -2 * natEq (zabs_congr (Γ := Γ) (u := q) (v := q - z) (by rw [ZT.toZ_sub, z0]; simp))

/-- The branch `|z| ≥ δ`: `3 |q − z| < δ` gives `δ < 2 |q|`. -/
theorem gap_far (hz : Γ ⊢[PRAAx] le δ (zabs z)) (hq : Γ ⊢[PRAAx] lt (num 3 * zabs (q - z)) δ) :
    Γ ⊢[PRAAx] lt δ (two * zabs q) := by
  have t : Γ ⊢[PRAAx] le (zabs z) (zabs q + zabs (-(q - z))) :=
    zabs_tri (by simp only [ZT.toZ_neg, ZT.toZ_sub]; ring)
  ipra_le 2 * sl hz + 2 * sl t + sl hq + 𝔞 (zabs (q - z)) with
    -2 * natEq (zabs_neg (Γ := Γ) (q - z))

/-- `thm:gap`: under `z = 0 ∨ |z| ≥ δ` and `3 |q − z| < δ`, `z = 0` holds exactly when `2 |q| < δ`. -/
theorem gap_decide (hz : Γ ⊢[PRAAx] ZT.eq z (ZT.natLit 0) ⋎ le δ (zabs z))
    (hq : Γ ⊢[PRAAx] lt (num 3 * zabs (q - z)) δ) :
    Γ ⊢[PRAAx] (ZT.eq z (ZT.natLit 0) ⟶ lt (two * zabs q) δ) ⋏ (lt (two * zabs q) δ ⟶ ZT.eq z (ZT.natLit 0)) := by
  refine .andI (.impI (gap_zero Prf.hyp0 hq.wk)) (.impI ?_)
  refine .orE hz.wk Prf.hyp0 ?_
  have f := gap_far (Prf.hyp0 : (le δ (zabs z) :: lt (two * zabs q) δ :: Γ) ⊢[PRAAx] _) hq.wk.wk
  have g : (le δ (zabs z) :: lt (two * zabs q) δ :: Γ) ⊢[PRAAx] lt (two * zabs q) δ := Prf.hyp0.wk
  exact not_succ_le_self δ _ (le_trans f (le_of_lt g))

end LeanProofs.IPRA.Foundations.GapDecision
