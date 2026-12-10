import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRootProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation

/-!
# The modulus of one sampled summand: the real exponent splits exactly

The sampled value of `t^(-s)` at `s = a/b + i·(u - v)/den` is
`weightedPhase K p a b u v den t = (rootWeight K a b t / 2^K) · phase`, where
`rootWeight K a b t = ⌊2^K · t^(-a/b)⌋` is the exact integer root weight and the phase has
absolute value at most `3`. The real factor is therefore an exact floor of `t^(-a/b)`, for every
`t ≥ 1`; no bound on `t` enters.

Write `D = 2^K` and, for a splitting `a = a₀ + d` of the numerator of the real part,

    x = rootWeight K a₀ b t,    y = rootWeight K d b t,    w = rootWeight K (a₀ + d) b t.

* `root_weight_split`: `x·y ≤ D·(w + 1)` and `D·w ≤ (x + 1)·(y + 1)`, for `1 ≤ b`, `1 ≤ t`. This
  is `t^(-(a₀ + d)/b) = t^(-a₀/b)·t^(-d/b)` for the floors, with the rounding of one unit of
  `1/2^K` in each factor.
* `weighted_phase_split`: `|weightedPhase K p (a₀ + d) b u v den t| ≤ 3·(x + 1)·(y + 1)/D²`.
* `weighted_phase_above`: for `1 ≤ T ≤ t`,

      |weightedPhase K p (a₀ + d) b u v den t| ≤ 3·(x + 1)·(rootWeight K d b T + 1)/D².

  The factor `t^(-d/b)` of a summand beyond `T` is replaced by its value at `T`.
* `weighted_phase_below`: for `1 ≤ t ≤ T`,

      |weightedPhase K p a b u v den t| · rootWeight K d b T ≤ 3·(rootWeight K (a + d) b t + 1),

  in the form `bounded (weightedPhase K p a b u v den t) (3·(x' + 1)) (rootWeight K d b T)` with
  `x' = rootWeight K (a + d) b t`, if `rootWeight K d b T ≥ 1`. Here the real part `a/b` lies to
  the left of the anchor `(a + d)/b`, and the factor `t^(d/b)` of a summand below `T` is replaced
  by its value at `T`.

In the application `a/b` is the real part of a vertex `z'` of the mesh, `a₀/b` is a real anchor
(the pole `c = 1` for `a₀ = b`, or a real vertex to the right of it), and `d/b = Re(z') - a₀/b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailModulus

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open RationalNonnegativePowerOrder (natural_power_order_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factors (x y t a d b : PTm n) : Γ ⊢[PRAAx]
    (pw x b*pw t a)*(pw y b*pw t d) ≐ pw t (a+d)*pw (x*y) b := by
  ipra_lc -(𝔞 (pw x b) * 𝔞 (pw y b)) * natEq (pw_add t a d) -
    𝔞 (pw t (a+d)) * natEq (pw_mul_bases x y b)

private theorem scaled (D w t a b : PTm n) : Γ ⊢[PRAAx]
    pw D b*(pw w b*pw t a) ≐ pw t a*pw (D*w) b := by
  ipra_lc -𝔞 (pw t a) * natEq (pw_mul_bases D w b)

/-- **The real exponent splits exactly.** With `D = 2^K`, `x = rootWeight K a₀ b t`,
`y = rootWeight K d b t` and `w = rootWeight K (a₀ + d) b t`:
`x·y ≤ D·(w + 1)` and `D·w ≤ (x + 1)·(y + 1)`. -/
theorem root_weight_split (K a₀ d b t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le one t) :
    let D := unit K
    let x := rootWeight K a₀ b t
    let y := rootWeight K d b t
    let w := rootWeight K (a₀+d) b t
    Γ ⊢[PRAAx] le (x*y) (D*succ w) ⋏ le (D*w) (succ x*succ y) :=
  let D := unit K
  let x := rootWeight K a₀ b t
  let y := rootWeight K d b t
  let w := rootWeight K (a₀+d) b t
  have hC := Common.pos_of_one_le (pw_one_le ht (a₀+d))
  have hD : Γ ⊢[PRAAx] pw two (K*b) ≐ pw D b := (pw_pow two K b).eqSymm
  .andI
    (natural_power_order_reflect _ _ _ hb (mul_le_cancel_at hC
      (le_trans (le_congr (factors x y t a₀ d b) (congrMul hD (.eqRefl _))
          (Common.mul_le_mul (rw_spec_le K a₀ b t hb) (rw_spec_le K d b t hb)))
        (le_congr (.eqRefl _) (scaled D (succ w) t (a₀+d) b)
          (mul_le_mul_left (pw D b) (PrincipalRealLeftWeight.next_bound K (a₀+d) b t ht))))))
    (natural_power_order_reflect _ _ _ hb (mul_le_cancel_at hC
      (le_trans (le_congr (scaled D w t (a₀+d) b) (.eqRefl _)
          (mul_le_mul_left (pw D b) (rw_spec_le K (a₀+d) b t hb)))
        (le_congr (congrMul hD (.eqRefl _)) (factors (succ x) (succ y) t a₀ d b)
          (Common.mul_le_mul (PrincipalRealLeftWeight.next_bound K a₀ b t ht)
            (PrincipalRealLeftWeight.next_bound K d b t ht))))))

/-- **The modulus of a sampled summand with the real exponent split.**
`|weightedPhase K p (a₀ + d) b u v den t| ≤ 3·(x + 1)·(y + 1)/4^K` with
`x = rootWeight K a₀ b t`, `y = rootWeight K d b t`. -/
theorem weighted_phase_split (K p a₀ d b u v den t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le one t) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p (a₀+d) b u v den t)
      (num 3*(succ (rootWeight K a₀ b t)*succ (rootWeight K d b t))) (unit K*unit K) :=
  have hD := unit_positive (Γ := Γ) K
  bounded_radius_mono _ _ _ _ _ hD (positive_product _ _ hD hD)
    (by ipra_le 3 * sl (root_weight_split K a₀ d b t hb ht).andE₂ * 𝔞 (unit K))
    (weighted_phase_bound K p (a₀+d) b u v den t (.andI ht hden))

/-- **A summand beyond `T`.** For `1 ≤ T ≤ t` the factor `t^(-d/b)` is at most its value at `T`:
`|weightedPhase K p (a₀ + d) b u v den t| ≤ 3·(x + 1)·(rootWeight K d b T + 1)/4^K`. -/
theorem weighted_phase_above (K p a₀ d b u v den t T : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hT : Γ ⊢[PRAAx] le one T) (hTt : Γ ⊢[PRAAx] le T t) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p (a₀+d) b u v den t)
      (num 3*(succ (rootWeight K a₀ b t)*succ (rootWeight K d b T))) (unit K*unit K) :=
  have hD := unit_positive (Γ := Γ) K
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hD) (positive_product _ _ hD hD)
    (by ipra_le 3 * sl (rw_anti (Γ := Γ) K d b hTt) * (𝔞 (rootWeight K a₀ b t) + 1) * 𝔞 (unit K) * 𝔞 (unit K))
    (weighted_phase_split K p a₀ d b u v den t hb (le_trans hT hTt) hden)

/-- **A summand below `T`, to the left of the anchor.** For `1 ≤ t ≤ T` and
`rootWeight K d b T ≥ 1`:
`|weightedPhase K p a b u v den t|·rootWeight K d b T ≤ 3·(rootWeight K (a + d) b t + 1)`. -/
theorem weighted_phase_below (K p a d b u v den t T : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le one t) (htT : Γ ⊢[PRAAx] le t T) (hden : Γ ⊢[PRAAx] le one den)
    (hy : Γ ⊢[PRAAx] le one (rootWeight K d b T)) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b u v den t)
      (num 3*succ (rootWeight K (a+d) b t)) (rootWeight K d b T) :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) hy
    (by ipra_le 3 * sl (root_weight_split K a d b t hb ht).andE₁ +
      3 * sl (rw_anti (Γ := Γ) K d b htT) * 𝔞 (rootWeight K a b t))
    (weighted_phase_bound K p a b u v den t (.andI ht hden))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailModulus
