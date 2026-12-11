import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.LogicTactics

/-!
# A quantitative floor for the density of the dyadic quadrature

Notation of `PrimeRemainderDyadicLaplaceQuadrature`: at the node `a = n_i` over the dyadic
denominator `b`, with near order `j`, `w = 2j + 2`, `θ = j/w < 1/2` and `y = a/b`, the density is

  `ρ_i = (a/b) · (β/D - R/Q)`,

`β/D ≥ 2 y^(-θ)` the barrier (`PrimeRemainderPositiveLaplaceBarrier.barrier_bounds`) and `R/Q` the
signed fractional remainder at `y`. The proof of positivity (`PrimeRemainderPositiveLaplaceDensity`)
bounds `R/Q ≤ E/I + 1/y` (`fractional_remainder_against_ceiling`) and `E/I ≤ k^(-θ) ≤ y^(-θ)` from
the near row at the ceiling `k = ⌈y⌉`, and so it has room: the barrier exceeds the remainder by
about `y^(-θ)`. This module makes the room explicit.

* `margin` (pure arithmetic): with `H ≥ 1`, `H b ≤ a` and `2^w a^j ≤ H^w b^j` (that is
  `2 y^θ ≤ H` and `1/y ≤ 1/H`), the barrier exceeds `R/Q` by at least `1/H`: `D Q ≤ H G` for the
  cleared gap `G = Qβ + DN - DP` of the density.
* `density_floor`: under `sourceReady` and the near row of the node, and the same two conditions,
  `ρ_i ≥ a / (b H)`, i.e. `ρ_i · (1/a) ≥ 1/(bH)`.

The proof is the positivity proof with the factor `2` of the barrier split: half of it pays
`E/I ≤ y^(-θ)`, the other half pays `1/y + 1/H ≤ 2/H ≤ y^(-θ)` (the root of `(X + δ)^w ≤ 2^w
max(X,δ)^w`, as in `PrimeRemainderFractionalPowerEnvelope`).

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoDensity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared (pw_le_cancel)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density sourceReady nearAt)
open PrimeRemainderPositiveLaplaceDensity (gap dyadic_density_from_near)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderDyadicCutoffBound (rightCutoff right_cutoff_bounds meshFactor dyadic_mesh_factor)
open PrimeRemainderFractionalCenteredBound
  (fractionalPos fractionalNeg fractionalDen fractional_remainder_against_ceiling integer_readback)
open PrimeRemainderHarmonicBound (remainderDen remainderPos remainderNeg)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open JoinNoGoOrder (lower_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem doubled (P E F B w : PTm n)
    (he : Γ ⊢[PRAAx] le (P*pw E w) B) (hf : Γ ⊢[PRAAx] le (P*pw F w) B) :
    Γ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) := by
  have go {Δ : List (Fm PTm n)} {X : PTm n} (hsum : Δ ⊢[PRAAx] le (E+F) (two*X))
      (hB : Δ ⊢[PRAAx] le (P*pw X w) B) : Δ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) :=
    le_trans (mul_le_mul_left P (pw_le_pw w hsum))
      (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw two w) hB))
  ipra_rcases le_total E F as hle | hge with [he, hf]
  · exact go (by ipra_le!) hf
  · exact go (by ipra_le!) he

/-- **The room of the barrier**, cleared. `F1` is the density identity `Qβ + DN = DP + G`, `F2` the
interpolation `R/Q ≤ E/I + b/a` (`R = P ∸ N`), `F3` the near row `k^(j+1) E^w ≤ I^w k`, `F4` the
barrier `b^j (2D)^w ≤ a^j β^w`, `F5` the ceiling `a ≤ k b`; `F6`, `F7` the two conditions on `H`.
Conclusion: `D Q ≤ H G`, i.e. `β/D - R/Q ≥ 1/H`. -/
theorem margin (a b H I E Q β Db P N G k j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hI : Γ ⊢[PRAAx] le one I) (hk : Γ ⊢[PRAAx] le one k)
    (hH : Γ ⊢[PRAAx] le one H)
    (F1 : Γ ⊢[PRAAx] Q*β+Db*N ≐ Db*P+G)
    (F2 : Γ ⊢[PRAAx] le (monus P N*(I*a)) (Q*(E*a+b*I)))
    (F3 : Γ ⊢[PRAAx] le (pw k (succ j)*pw E (succ (j+succ j))) (pw I (succ (j+succ j))*k))
    (F4 : Γ ⊢[PRAAx] le (pw b j*pw (two*Db) (succ (j+succ j))) (pw a j*pw β (succ (j+succ j))))
    (F5 : Γ ⊢[PRAAx] le a (k*b))
    (F6 : Γ ⊢[PRAAx] le (H*b) a)
    (F7 : Γ ⊢[PRAAx] le (pw two (succ (j+succ j))*pw a j) (pw H (succ (j+succ j))*pw b j)) :
    Γ ⊢[PRAAx] le (Db*Q) (H*G) := by
  let w := succ (j+succ j)
  have hbj : Γ ⊢[PRAAx] le one (pw b j) := pw_one_le hb j
  -- the near row without the factor `k`
  have hpow : Γ ⊢[PRAAx] le (pw k j*pw E w) (pw I w) :=
    Common.mul_cancel_le hk (le_congr (by ipra_pow_eq using [w]) (by ipra_pow_eq using [w]) F3)
  have haj : Γ ⊢[PRAAx] le (pw a j) (pw k j*pw b j) := le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw j F5)
  -- (A) `(2D)^w ≤ k^j β^w` and `E^w (2D)^w ≤ I^w β^w`
  have A1 : Γ ⊢[PRAAx] le (pw (two*Db) w) (pw k j*pw β w) :=
    Common.mul_cancel_le hbj (by dsimp only [w]; ipra_le! with [F4, haj])
  have hA : Γ ⊢[PRAAx] le (pw E w*pw (two*Db) w) (pw I w*pw β w) := by ipra_le! with [A1, hpow]
  -- (B) `2^w (2D)^w ≤ β^w H^w` and `((bH + a) 2D)^w ≤ (β a H)^w`
  have B1 : Γ ⊢[PRAAx] le (pw two w*pw (two*Db) w) (pw β w*pw H w) :=
    Common.mul_cancel_le hbj (by dsimp only [w]; ipra_le! with [F4, F7])
  have hB : Γ ⊢[PRAAx] le (pw ((b*H+a)*(two*Db)) w) (pw (β*(a*H)) w) :=
    le_trans (pw_le_pw w (mul_le_mul_right (two*Db) (by ipra_le! with [F6] : Γ ⊢[PRAAx] le (b*H+a) (two*a))))
      (le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (pw a w) B1))
  -- (C) the two halves of `D (E a H + I (b H + a)) ≤ β I a H`
  let x₁ := E*(a*H)
  let x₂ := I*(b*H+a)
  have C1 : Γ ⊢[PRAAx] le (pw (two*Db) w*pw x₁ w) (pw (β*(I*(a*H))) w) :=
    le_congr (by ipra_pow_eq using [x₁]) (by ipra_pow_eq) (mul_le_mul_right (pw (a*H) w) hA)
  have C2 : Γ ⊢[PRAAx] le (pw (two*Db) w*pw x₂ w) (pw (β*(I*(a*H))) w) :=
    le_congr (by ipra_pow_eq using [x₂]) (by ipra_pow_eq) (mul_le_mul_left (pw I w) hB)
  have hC : Γ ⊢[PRAAx] le (Db*(E*(a*H)+I*(b*H+a))) (β*(I*(a*H))) := pw_le_cancel (k := j+succ j)
    (Common.mul_cancel_le (pw_one_le Common.one_le_two w)
      (le_congr (by ipra_pow_eq using [x₁, x₂]) (.eqRefl _) (doubled _ x₁ x₂ _ w C1 C2)))
  -- (D) the gap
  have hQβ : Γ ⊢[PRAAx] le (Q*β) (Db*monus P N+G) := by ipra_le! with [Common.le_add_monus P N, F1]
  have hIa : Γ ⊢[PRAAx] le one (I*a) := Common.one_le_mul _ _ hI (le_trans (Common.one_le_mul _ _ hH hb) F6)
  exact Common.mul_cancel_le hIa
    (by ipra_le! with [mul_le_mul_left Q hC, mul_le_mul_left (I*a*H) hQβ, mul_le_mul_left (Db*H) F2])

/-- **The density floor** `ρ_i ≥ a/(bH)` at a node with `H b ≤ a` and `2^w a^j ≤ H^w b^j`. -/
theorem density_floor (g : Grid) (i y H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] sourceReady g y) (hn : Γ ⊢[PRAAx] nearAt g i y)
    (hlow : Γ ⊢[PRAAx] le (H*nodeDen g y) (nodeNum g i y))
    (hhigh : Γ ⊢[PRAAx] le (pw two (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*
        pw (nodeNum g i y) (scalarAt g.nearOrder y))
      (pw H (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*pw (nodeDen g y) (scalarAt g.nearOrder y))) :
    Γ ⊢[PRAAx] lower (density g i y) (nodeNum g i y) (nodeDen g y*H) := by
  let data := g.source; let a := nodeNum g i y; let v := scalarAt g.gridClock y
  let b := nodeDen g y; let p := scalarAt g.logClock y; let j := scalarAt g.nearOrder y
  let t := succ j; let w := succ (j+succ j); let Db := unit (scalarAt g.barrierClock y)
  let cneg := scalarAt g.centerNeg y; let cpos := scalarAt g.centerPos y
  let k := rightCutoff a b; let m := meshFactor p v
  let P := fractionalPos data a b k y cneg; let N := fractionalNeg data a b m y cpos
  let Q := fractionalDen data a y; let G := gap a b j w Db P N Q; let β := barrier a b j w Db
  let yk := pairT k y; let I := remainderDen (atCutoff data) yk
  let E := monus (remainderPos (atCutoff data) yk cneg) (remainderNeg (atCutoff data) yk cpos)
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus y) := hs.andE₂.andE₁
  have den := dyadic_density_from_near data a v p j y cneg cpos Db ha hs.andE₁ hq (unit_positive _)
    hs.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂
  have factor := dyadic_mesh_factor p v hs.andE₁
  have meshRead : Γ ⊢[PRAAx] scalarAt data.mesh y ≐ b*m := hs.andE₂.andE₂.andE₂.eqTrans factor.andE₂
  have cut := right_cutoff_bounds a b hb
  have F2 : Γ ⊢[PRAAx] le (monus P N*(I*a)) (Q*(E*a+b*I)) :=
    fractional_remainder_against_ceiling data a b m k y cneg cpos meshRead factor.andE₁ ha hq
      cut.andE₂.andE₁ cut.andE₂.andE₂ hn.andE₁
  have F3 : Γ ⊢[PRAAx] le (pw k (succ j)*pw E w) (pw I w*k) :=
    le_congr (by ipra_pow_eq using [w, t]) (by ipra_pow_eq using [w, t]) hn.andE₂
  have hI : Γ ⊢[PRAAx] le one I := le_congr (.eqRefl _)
    (integer_readback data b m k y cneg cpos meshRead).andE₁.eqSymm (by ipra_pos [totient_positive (Γ := Γ) _ hq, cut.andE₁])
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos [totient_positive (Γ := Γ) _ hq, le_trans hb ha]
  have hm := margin a b H I E Q β Db P N G k j hb hI cut.andE₁ hH den.andE₁ F2 F3
    (barrier_bounds a b j w Db ha).andE₂.andE₁ cut.andE₂.andE₁ hlow hhigh
  exact lower_radius (a*G) (b*Db*Q) a (b*H)
    (by ipra_pos [hb, unit_positive (Γ := Γ) (scalarAt g.barrierClock y), hQ]) (by ipra_pos [hb, hH])
    (by dsimp only [a, b, G, Db, Q] at hm ⊢; ipra_le! with [hm])

#print axioms margin
#print axioms density_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoDensity
