import IPRADerivations.DiophantineNumberTheory.ConicNonzero
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.AlgebraTactics

/-!
# The inverse of the conic parametrization

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Theorem `thm:conic-param`, the construction of
the inverse and the recovery of every parameter. For a transformed conic point `(u, v, w)` with
`u L(v, w) + R(v, w) = 0`:

* `inverse_L_ne_zero`: "If `(v, w) ≠ (0, 0)`, then `L(v, w) ≠ 0`: otherwise this equation would also give
  `R(v, w) = 0`, contrary to the two identities above" (via `ConicNonzero.no_common_zero`);
* `inverse_scaling`: "`F(v, w) = (−R(v, w), v L(v, w), w L(v, w)) = L(v, w)(u, v, w)`", so the inverse parameter
  is `[v : w]`;
* `recover_regular`: when `L(s, t) ≠ 0` the last two coordinates `(s L, t L)` of `F(s, t)` give back `[s : t]`
  (cross products agree);
* `recover_tangent`: when `L(s, t) = 0`, `(s, t)` is proportional to `(−m, ℓ)` (`s ℓ = t (−m)`);
* `tangent_t_ne_zero`: "if `ℓ ≠ 0`, the equation `ℓ s = −m t` ... forces `t ≠ 0`" (for `(s, t) ≠ 0`);
* `tangent_emm_ne_zero`, `tangent_t_zero`: "if `ℓ = 0`, then `m ≠ 0`, `t = 0`" (from `r ≠ 0`).
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.ConicInverse

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.ConicIdentities (Form)
open LeanProofs.IPRA.DiophantineNumberTheory.ConicNonzero (no_common_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `L` in terms of the atoms `ℓ`, `m`. -/
theorem toZ_L' (Q : Form n) (p0 p1 p2 V W : ZT n) :
    ZT.toZ Γ (Q.L p0 p1 p2 V W) = ZT.toZ Γ (Q.ell p0 p1 p2) * ZT.toZ Γ V + ZT.toZ Γ (Q.emm p0 p1 p2) * ZT.toZ Γ W := by
  simp [Form.L]

/-- On the transformed conic `u L(v, w) + R(v, w) = 0`, a nonzero `(v, w)` has `L(v, w) ≠ 0`. -/
theorem inverse_L_ne_zero (Q : Form n) {p0 p1 p2 u v w : ZT n}
    (hr : Γ ⊢[PRAAx] neg (ZT.eq (Q.r p0 p1 p2) (ZT.natLit 0)))
    (hu : Γ ⊢[PRAAx] ZT.eq (u * Q.L p0 p1 p2 v w + Q.R v w) (ZT.natLit 0))
    (hvw : Γ ⊢[PRAAx] neg (ZT.eq v (ZT.natLit 0) ⋏ ZT.eq w (ZT.natLit 0))) :
    Γ ⊢[PRAAx] neg (ZT.eq (Q.L p0 p1 p2 v w) (ZT.natLit 0)) := by
  ipra_enter [h0]
  exact Prf.impE hvw.wk (no_common_zero Q hr.wk h0 (by ipra_alg with [hu, h0]))

/-- `F(v, w) = L(v, w) (u, v, w)` on the transformed conic. -/
theorem inverse_scaling (Q : Form n) {p0 p1 p2 u v w : ZT n}
    (hu : Γ ⊢[PRAAx] ZT.eq (u * Q.L p0 p1 p2 v w + Q.R v w) (ZT.natLit 0)) :
    (Γ ⊢[PRAAx] ZT.eq (-Q.R v w) (Q.L p0 p1 p2 v w * u)) ∧
    (Γ ⊢[PRAAx] ZT.eq (v * Q.L p0 p1 p2 v w) (Q.L p0 p1 p2 v w * v)) ∧
    (Γ ⊢[PRAAx] ZT.eq (w * Q.L p0 p1 p2 v w) (Q.L p0 p1 p2 v w * w)) := by
  ipra_alg with [hu]

/-- The last two coordinates of `F(s, t)` give back `[s : t]`: `(s L) t = (t L) s`. -/
theorem recover_regular (Q : Form n) (p0 p1 p2 s t : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (s * Q.L p0 p1 p2 s t * t) (t * Q.L p0 p1 p2 s t * s) :=
  ZT.derive (by simp only [ZT.toZ_mul]; ring)

/-- When `L(s, t) = 0`, `[s : t] = [−m : ℓ]`: `s ℓ = t (−m)`. -/
theorem recover_tangent (Q : Form n) {p0 p1 p2 s t : ZT n}
    (hL : Γ ⊢[PRAAx] ZT.eq (Q.L p0 p1 p2 s t) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] ZT.eq (s * Q.ell p0 p1 p2) (t * -Q.emm p0 p1 p2) := by
  ipra_alg with [hL] using [toZ_L']

/-- If `ℓ ≠ 0`, `L(s, t) = 0` and `(s, t) ≠ 0`, then `t ≠ 0`. -/
theorem tangent_t_ne_zero (Q : Form n) {p0 p1 p2 s t : ZT n}
    (hl : Γ ⊢[PRAAx] neg (ZT.eq (Q.ell p0 p1 p2) (ZT.natLit 0)))
    (hL : Γ ⊢[PRAAx] ZT.eq (Q.L p0 p1 p2 s t) (ZT.natLit 0))
    (hst : Γ ⊢[PRAAx] neg (ZT.eq s (ZT.natLit 0) ⋏ ZT.eq t (ZT.natLit 0))) :
    Γ ⊢[PRAAx] neg (ZT.eq t (ZT.natLit 0)) := by
  ipra_enter [ht]
  have hs : (ZT.eq t (ZT.natLit 0) :: Γ) ⊢[PRAAx] ZT.eq s (ZT.natLit 0) := by
    have _ := hl.wk (ψ := ZT.eq t (ZT.natLit 0))
    ipra_cancel (Q.ell p0 p1 p2) with [hL, ht] using [toZ_L']
  exact Prf.impE hst.wk (.andI hs ht)

/-- If `ℓ = 0` and `r ≠ 0`, then `m ≠ 0`. -/
theorem tangent_emm_ne_zero (Q : Form n) {p0 p1 p2 : ZT n}
    (hr : Γ ⊢[PRAAx] neg (ZT.eq (Q.r p0 p1 p2) (ZT.natLit 0)))
    (hl : Γ ⊢[PRAAx] ZT.eq (Q.ell p0 p1 p2) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] neg (ZT.eq (Q.emm p0 p1 p2) (ZT.natLit 0)) := by
  ipra_enter [hm]
  exact Prf.impE hr.wk (by ipra_alg with [hl, hm] using [Form.toZ_r])

/-- If `ℓ = 0`, `r ≠ 0` and `L(s, t) = 0`, then `t = 0` (so `[s : t] = [1 : 0] = [−m : ℓ]`). -/
theorem tangent_t_zero (Q : Form n) {p0 p1 p2 s t : ZT n}
    (hr : Γ ⊢[PRAAx] neg (ZT.eq (Q.r p0 p1 p2) (ZT.natLit 0)))
    (hl : Γ ⊢[PRAAx] ZT.eq (Q.ell p0 p1 p2) (ZT.natLit 0))
    (hL : Γ ⊢[PRAAx] ZT.eq (Q.L p0 p1 p2 s t) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] ZT.eq t (ZT.natLit 0) := by
  have _ := tangent_emm_ne_zero Q hr hl
  ipra_cancel (Q.emm p0 p1 p2) with [hl, hL] using [toZ_L']

end LeanProofs.IPRA.DiophantineNumberTheory.ConicInverse
