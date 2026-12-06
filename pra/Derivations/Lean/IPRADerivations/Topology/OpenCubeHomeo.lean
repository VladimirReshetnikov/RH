import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderCertificates

/-!
# The open cube is homeomorphic to Euclidean space

Packet: `topology/general_topology_ipra_2026-11-19`, `paper/sections/04_metric.tex`, Proposition
`prop:euclidean-open-cube`: coordinatewise `h(t) = t/(1+|t|)`, `h⁻¹(s) = s/(1−|s|)` give `ℝ^d ≅ (−1,1)^d`; the forward
map is `1`-Lipschitz in sup norm, and on `|s_i| ≤ 1 − δ` the inverse is `δ^{−2}`-Lipschitz. The proof is "rational case
splits": same sign and opposite sign, on the magnitudes. With `|a − b|` the natural distance `AbsDiff.absd`:

* forward map, magnitudes `t, u ≥ 0`:
  - `fwd_same`: `|t(1+u) − u(1+t)| = |t − u|`, so `|h(t) − h(u)| = |t − u|/((1+t)(1+u)) ≤ |t − u|`
    (`fwd_same_le`, cleared by `(1+t)(1+u)`);
  - `fwd_opp`: `t(1+u) + u(1+t) ≤ (t + u)(1+t)(1+u)`, i.e. `|h(t)| + |h(u)| ≤ |t| + |u|` (opposite signs);
  - `fwd_bound`: `t ≤ 1 + t`, i.e. `h(t) < 1`;
* inverse map, `s = σ/M`, `v = τ/M` with `σ, τ ≤ M − D` (`D = δM ≥ 1`):
  - `inv_same`: `|σ(M−τ) − τ(M−σ)| = M|σ − τ|`, and `inv_den`: `D² ≤ (M−σ)(M−τ)`, so
    `inv_same_le`: `D² |σ(M−τ) − τ(M−σ)| ≤ M |σ − τ| (M−σ)(M−τ)`, i.e.
    `|h⁻¹(s) − h⁻¹(v)| ≤ |s − v|/δ²` for `s, v` of the same sign;
  - `inv_opp`: `D² (σ(M−τ) + τ(M−σ)) ≤ M (σ + τ)(M−σ)(M−τ)`, the sum of the one-sided estimates across zero;
* the maps are inverse: `inv_fwd`: `h⁻¹(a/(b+a)) = a/b` (`(b + a) − a = b`), and `fwd_inv`: `h(σ/(M−σ)) = σ/M`
  (`(M − σ) + σ = M` for `σ ≤ M`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Topology.OpenCubeHomeo

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- `monus (x + c) (y + c) = monus x y`. -/
theorem monus_add_cancel (x y c : PTm n) : Γ ⊢[PRAAx] monus (x + c) (y + c) ≐ monus x y := by
  refine .orE (le_total y x) ?_ ?_
  · ipra_branch h
    have h1 : le y x :: Γ ⊢[PRAAx] le (y + c) (x + c) := by ipra_le sl h
    ipra_lc natEq (eq_add_of_le h) - natEq (eq_add_of_le h1)
  · ipra_branch h
    have h1 : le x y :: Γ ⊢[PRAAx] le (x + c) (y + c) := by ipra_le sl h
    exact h1.eqTrans h.eqSymm

/-! ## The forward map -/

/-- `|t(1+u) − u(1+t)| = |t − u|`. -/
theorem fwd_same (t u : PTm n) : Γ ⊢[PRAAx] absd (t * succ u) (u * succ t) ≐ absd t u := by
  have e1 : Γ ⊢[PRAAx] t * succ u ≐ t + t * u := by ipra_ring
  have e2 : Γ ⊢[PRAAx] u * succ t ≐ u + t * u := by ipra_ring
  exact congrAdd ((congrMonus e1 e2).eqTrans (monus_add_cancel _ _ _))
    ((congrMonus e2 e1).eqTrans (monus_add_cancel _ _ _))

/-- `|h(t) − h(u)| ≤ |t − u|` for `t, u ≥ 0`, cleared: `|t(1+u) − u(1+t)| ≤ |t − u| (1+t)(1+u)`. -/
theorem fwd_same_le (t u : PTm n) :
    Γ ⊢[PRAAx] le (absd (t * succ u) (u * succ t)) (absd t u * (succ t * succ u)) := by
  ipra_le 𝔞 (absd t u) * (𝔞 t + 𝔞 u + 𝔞 t * 𝔞 u) with -natEq (fwd_same (Γ := Γ) t u)

/-- `|h(t)| + |h(u)| ≤ |t| + |u|`, cleared: `t(1+u) + u(1+t) ≤ (t + u)(1+t)(1+u)`. -/
theorem fwd_opp (t u : PTm n) :
    Γ ⊢[PRAAx] le (t * succ u + u * succ t) ((t + u) * (succ t * succ u)) := by
  ipra_le 𝔞 t * 𝔞 t + 𝔞 u * 𝔞 u + 𝔞 t * 𝔞 t * 𝔞 u + 𝔞 t * 𝔞 u * 𝔞 u

/-- `h(t) < 1`: `t < 1 + t`. -/
theorem fwd_bound (t : PTm n) : Γ ⊢[PRAAx] lt t (succ t) := le_refl _

/-! ## The inverse map -/

/-- `|σ(M−τ) − τ(M−σ)| = M |σ − τ|` for `σ, τ ≤ M`. -/
theorem inv_same {σ τ M : PTm n} (hs : Γ ⊢[PRAAx] le σ M) (ht : Γ ⊢[PRAAx] le τ M) :
    Γ ⊢[PRAAx] absd (σ * monus M τ) (τ * monus M σ) ≐ M * absd σ τ := by
  have a1 : Γ ⊢[PRAAx] σ * monus M τ + σ * τ ≐ M * σ := by
    ipra_lc (-(𝔞 σ)) * natEq (eq_add_of_le ht)
  have a2 : Γ ⊢[PRAAx] τ * monus M σ + σ * τ ≐ M * τ := by
    ipra_lc (-(𝔞 τ)) * natEq (eq_add_of_le hs)
  have m1 : Γ ⊢[PRAAx] monus (σ * monus M τ) (τ * monus M σ) ≐ monus (M * σ) (M * τ) :=
    (monus_add_cancel _ _ (σ * τ)).eqSymm.eqTrans (congrMonus a1 a2)
  have m2 : Γ ⊢[PRAAx] monus (τ * monus M σ) (σ * monus M τ) ≐ monus (M * τ) (M * σ) :=
    (monus_add_cancel _ _ (σ * τ)).eqSymm.eqTrans (congrMonus a2 a1)
  refine (congrAdd m1 m2).eqTrans ?_
  refine .orE (le_total σ τ) ?_ ?_
  · ipra_branch h
    have hM : le σ τ :: Γ ⊢[PRAAx] le (M * σ) (M * τ) := by ipra_le 𝔞 M * sl h
    ipra_lc natEq hM - natEq (eq_add_of_le hM) - 𝔞 M * natEq h + 𝔞 M * natEq (eq_add_of_le h)
  · ipra_branch h
    have hM : le τ σ :: Γ ⊢[PRAAx] le (M * τ) (M * σ) := by ipra_le 𝔞 M * sl h
    ipra_lc natEq hM - natEq (eq_add_of_le hM) - 𝔞 M * natEq h + 𝔞 M * natEq (eq_add_of_le h)

/-- `D² ≤ (M − σ)(M − τ)` for `σ, τ ≤ M − D`. -/
theorem inv_den {σ τ M D : PTm n} (hs : Γ ⊢[PRAAx] le (σ + D) M) (ht : Γ ⊢[PRAAx] le (τ + D) M) :
    Γ ⊢[PRAAx] le (D * D) (monus M σ * monus M τ) := by
  have ls : Γ ⊢[PRAAx] le σ M := by ipra_le sl hs + 𝔞 D
  have lt' : Γ ⊢[PRAAx] le τ M := by ipra_le sl ht + 𝔞 D
  ipra_le sl hs * sl ht + 𝔞 D * sl hs + 𝔞 D * sl ht with
    -𝔞 (monus M τ) * natEq (eq_add_of_le ls) - (𝔞 M - 𝔞 σ) * natEq (eq_add_of_le lt')

/-- `|h⁻¹(s) − h⁻¹(v)| ≤ |s − v|/δ²` for `s = σ/M`, `v = τ/M` of the same sign, `σ, τ ≤ M − D`:
`D² |σ(M−τ) − τ(M−σ)| ≤ M |σ − τ| (M−σ)(M−τ)`. -/
theorem inv_same_le {σ τ M D : PTm n} (hs : Γ ⊢[PRAAx] le (σ + D) M) (ht : Γ ⊢[PRAAx] le (τ + D) M) :
    Γ ⊢[PRAAx] le (D * D * absd (σ * monus M τ) (τ * monus M σ)) (M * absd σ τ * (monus M σ * monus M τ)) := by
  have ls : Γ ⊢[PRAAx] le σ M := by ipra_le sl hs + 𝔞 D
  have lt' : Γ ⊢[PRAAx] le τ M := by ipra_le sl ht + 𝔞 D
  ipra_le 𝔞 (M * absd σ τ) * sl (inv_den hs ht) with -𝔞 (D * D) * natEq (inv_same ls lt')

/-- Across zero: `D² (σ(M−τ) + τ(M−σ)) ≤ M (σ + τ)(M−σ)(M−τ)`, i.e. `|h⁻¹(s)| + |h⁻¹(v)| ≤ (|s| + |v|)/δ²`. -/
theorem inv_opp {σ τ M D : PTm n} (hs : Γ ⊢[PRAAx] le (σ + D) M) (ht : Γ ⊢[PRAAx] le (τ + D) M) :
    Γ ⊢[PRAAx] le (D * D * (σ * monus M τ + τ * monus M σ)) (M * (σ + τ) * (monus M σ * monus M τ)) := by
  have ls : Γ ⊢[PRAAx] le σ M := by ipra_le sl hs + 𝔞 D
  have lt' : Γ ⊢[PRAAx] le τ M := by ipra_le sl ht + 𝔞 D
  have num : Γ ⊢[PRAAx] le (σ * monus M τ + τ * monus M σ) (M * (σ + τ)) := by
    ipra_le 2 * 𝔞 σ * 𝔞 τ with 𝔞 σ * natEq (eq_add_of_le lt') + 𝔞 τ * natEq (eq_add_of_le ls)
  ipra_le sl (inv_den hs ht) * sl num + 𝔞 (D * D) * sl num +
    𝔞 (σ * monus M τ + τ * monus M σ) * sl (inv_den hs ht)

/-! ## The maps are inverse -/

/-- `h⁻¹(h(a/b)) = a/b`: `h(a/b) = a/(b + a)` and `(b + a) − a = b`. -/
theorem inv_fwd (a b : PTm n) : Γ ⊢[PRAAx] monus (b + a) a ≐ b :=
  (congrMonus (.eqRefl _) (zero_add a).eqSymm).eqTrans ((monus_add_cancel b zero a).eqTrans (monus_zero b))

/-- `h(h⁻¹(σ/M)) = σ/M`: `h⁻¹(σ/M) = σ/(M − σ)` and `(M − σ) + σ = M` for `σ ≤ M`. -/
theorem fwd_inv {σ M : PTm n} (hs : Γ ⊢[PRAAx] le σ M) : Γ ⊢[PRAAx] monus M σ + σ ≐ M :=
  (add_comm _ _).eqTrans (eq_add_of_le hs).eqSymm

end LeanProofs.IPRA.Topology.OpenCubeHomeo
