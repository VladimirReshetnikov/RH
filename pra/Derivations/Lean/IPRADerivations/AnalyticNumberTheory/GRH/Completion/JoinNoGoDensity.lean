import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature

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
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared (pw_le_cancel)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density integerCutoff meshScale sourceReady nearAt)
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
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem doubled (P E F B w : PTm n)
    (he : Γ ⊢[PRAAx] le (P*pw E w) B) (hf : Γ ⊢[PRAAx] le (P*pw F w) B) :
    Γ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) := by
  refine .orE (le_total E F) ?_ ?_
  · let Δ := le E F :: Γ
    have pair : Δ ⊢[PRAAx] le (E+F) (two*F) :=
      le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right F Prf.hyp0)
    exact (show Δ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) from
      le_trans (mul_le_mul_left P (pw_le_pw w pair))
        (le_congr ((congrMul (.eqRefl P) (pw_mul_bases two F w)).eqTrans (by ipra_ring)).eqSymm
          (.eqRefl _) (mul_le_mul_left (pw two w) hf.wk)))
  · let Δ := le F E :: Γ
    have pair : Δ ⊢[PRAAx] le (E+F) (two*E) :=
      le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left E Prf.hyp0)
    exact (show Δ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) from
      le_trans (mul_le_mul_left P (pw_le_pw w pair))
        (le_congr ((congrMul (.eqRefl P) (pw_mul_bases two E w)).eqTrans (by ipra_ring)).eqSymm
          (.eqRefl _) (mul_le_mul_left (pw two w) he.wk)))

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
  have e1 : Γ ⊢[PRAAx] pw k (succ j)*pw E w ≐ k*(pw k j*pw E w) :=
    (congrMul (pw_succ k j) (.eqRefl _)).eqTrans (by ipra_ring)
  have hpow : Γ ⊢[PRAAx] le (pw k j*pw E w) (pw I w) := Common.mul_cancel_le hk (le_congr e1 (mul_comm _ _) F3)
  have haj : Γ ⊢[PRAAx] le (pw a j) (pw k j*pw b j) := le_congr (.eqRefl _) (pw_mul_bases k b j) (pw_le_pw j F5)
  -- (A) `(2D)^w ≤ k^j β^w` and `E^w (2D)^w ≤ I^w β^w`
  have A1 : Γ ⊢[PRAAx] le (pw (two*Db) w) (pw k j*pw β w) :=
    Common.mul_cancel_le hbj (by ipra_le sl F4+𝔞 (pw β w)*sl haj)
  have hA : Γ ⊢[PRAAx] le (pw E w*pw (two*Db) w) (pw I w*pw β w) := by
    ipra_le 𝔞 (pw E w)*sl A1+𝔞 (pw β w)*sl hpow
  -- (B) `2^w (2D)^w ≤ β^w H^w` and `((bH + a) 2D)^w ≤ (β a H)^w`
  have B1 : Γ ⊢[PRAAx] le (pw two w*pw (two*Db) w) (pw β w*pw H w) :=
    Common.mul_cancel_le hbj (by ipra_le 𝔞 (pw two w)*sl F4+𝔞 (pw β w)*sl F7)
  have hsum : Γ ⊢[PRAAx] le ((b*H+a)*(two*Db)) ((two*a)*(two*Db)) :=
    mul_le_mul_right _ (by ipra_le sl F6)
  have e2 : Γ ⊢[PRAAx] pw ((two*a)*(two*Db)) w ≐ pw a w*(pw two w*pw (two*Db) w) :=
    (pw_mul_bases _ _ w).eqTrans ((congrMul (pw_mul_bases two a w) (.eqRefl _)).eqTrans (by ipra_ring))
  have e3 : Γ ⊢[PRAAx] pw (β*(a*H)) w ≐ pw a w*(pw β w*pw H w) :=
    (pw_mul_bases β (a*H) w).eqTrans ((congrMul (.eqRefl _) (pw_mul_bases a H w)).eqTrans (by ipra_ring))
  have hB : Γ ⊢[PRAAx] le (pw ((b*H+a)*(two*Db)) w) (pw (β*(a*H)) w) :=
    le_trans (pw_le_pw w hsum) (le_congr e2.eqSymm e3.eqSymm (mul_le_mul_left (pw a w) B1))
  -- (C) the two halves of `D (E a H + I (b H + a)) ≤ β I a H`
  let x₁ := E*(a*H)
  let x₂ := I*(b*H+a)
  let V := I*(a*H)
  let Pp := pw (two*Db) w
  let Bb := pw (β*V) w
  have e4 : Γ ⊢[PRAAx] Pp*pw x₁ w ≐ (pw E w*Pp)*pw (a*H) w :=
    (congrMul (.eqRefl _) (pw_mul_bases E (a*H) w)).eqTrans (by ipra_ring)
  have e5 : Γ ⊢[PRAAx] Bb ≐ (pw I w*pw β w)*pw (a*H) w :=
    (congrAp2 powF (.eqRefl w) (by ipra_ring : Γ ⊢[PRAAx] β*(I*(a*H)) ≐ (I*β)*(a*H))).eqTrans
      ((pw_mul_bases (I*β) (a*H) w).eqTrans (congrMul (pw_mul_bases I β w) (.eqRefl _)))
  have C1 : Γ ⊢[PRAAx] le (Pp*pw x₁ w) Bb := le_congr e4.eqSymm e5.eqSymm (mul_le_mul_right (pw (a*H) w) hA)
  have e6 : Γ ⊢[PRAAx] Pp*pw x₂ w ≐ pw I w*pw ((b*H+a)*(two*Db)) w :=
    (congrMul (.eqRefl _) (pw_mul_bases I (b*H+a) w)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] Pp*(pw I w*pw (b*H+a) w) ≐ pw I w*(pw (b*H+a) w*Pp)).eqTrans
        (congrMul (.eqRefl _) (pw_mul_bases (b*H+a) (two*Db) w).eqSymm))
  have e7 : Γ ⊢[PRAAx] Bb ≐ pw I w*pw (β*(a*H)) w :=
    (congrAp2 powF (.eqRefl w) (by ipra_ring : Γ ⊢[PRAAx] β*(I*(a*H)) ≐ I*(β*(a*H)))).eqTrans (pw_mul_bases I _ w)
  have C2 : Γ ⊢[PRAAx] le (Pp*pw x₂ w) Bb := le_congr e6.eqSymm e7.eqSymm (mul_le_mul_left (pw I w) hB)
  have D2 := doubled Pp x₁ x₂ Bb w C1 C2
  have e8 : Γ ⊢[PRAAx] Pp*pw (x₁+x₂) w ≐ pw two w*pw (Db*(x₁+x₂)) w :=
    (congrMul (pw_mul_bases two Db w) (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (pw two w*pw Db w)*pw (x₁+x₂) w ≐ pw two w*(pw Db w*pw (x₁+x₂) w)).eqTrans
        (congrMul (.eqRefl _) (pw_mul_bases Db (x₁+x₂) w).eqSymm))
  have hC0 : Γ ⊢[PRAAx] le (pw (Db*(x₁+x₂)) w) Bb :=
    Common.mul_cancel_le (pw_one_le Common.one_le_two w) (le_congr e8 (.eqRefl _) D2)
  have hC : Γ ⊢[PRAAx] le (Db*(E*(a*H)+I*(b*H+a))) (β*(I*(a*H))) := pw_le_cancel hC0
  -- (D) the gap
  have hP : Γ ⊢[PRAAx] le P (N+monus P N) := Common.le_add_monus P N
  have hQβ : Γ ⊢[PRAAx] le (Q*β) (Db*monus P N+G) := by ipra_le 𝔞 Db*sl hP with -natEq F1
  have key : Γ ⊢[PRAAx] le ((I*a)*(Db*Q)) ((I*a)*(H*G)) := by
    ipra_le 𝔞 Q*sl hC+𝔞 I*𝔞 a*𝔞 H*sl hQβ+𝔞 Db*𝔞 H*sl F2
  have ha : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_mul _ _ hH hb) F6
  exact Common.mul_cancel_le (Common.one_le_mul _ _ hI ha) key

/-- **The density floor** `ρ_i ≥ a/(bH)` at a node with `H b ≤ a` and `2^w a^j ≤ H^w b^j`. -/
theorem density_floor (g : Grid) (i y H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] sourceReady g y) (hn : Γ ⊢[PRAAx] nearAt g i y)
    (hlow : Γ ⊢[PRAAx] le (H*nodeDen g y) (nodeNum g i y))
    (hhigh : Γ ⊢[PRAAx] le (pw two (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*
        pw (nodeNum g i y) (scalarAt g.nearOrder y))
      (pw H (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*pw (nodeDen g y) (scalarAt g.nearOrder y))) :
    Γ ⊢[PRAAx] lower (density g i y) (nodeNum g i y) (nodeDen g y*H) := by
  let data := g.source
  let a := nodeNum g i y
  let v := scalarAt g.gridClock y
  let b := nodeDen g y
  let p := scalarAt g.logClock y
  let j := scalarAt g.nearOrder y
  let t := succ j
  let w := succ (j+succ j)
  let u := scalarAt g.barrierClock y
  let Db := unit u
  let cneg := scalarAt g.centerNeg y
  let cpos := scalarAt g.centerPos y
  let k := rightCutoff a b
  let m := meshFactor p v
  let P := fractionalPos data a b k y cneg
  let N := fractionalNeg data a b m y cpos
  let Q := fractionalDen data a y
  let G := gap a b j w Db P N Q
  let β := barrier a b j w Db
  let hh := atCutoff data
  let yk := pairT k y
  let I := remainderDen hh yk
  let E := monus (remainderPos hh yk cneg) (remainderNeg hh yk cpos)
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus y) := hs.andE₂.andE₁
  have den := dyadic_density_from_near data a v p j y cneg cpos Db ha hs.andE₁ hq (unit_positive u)
    hs.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂
  have F1 : Γ ⊢[PRAAx] Q*β+Db*N ≐ Db*P+G := den.andE₁
  have factor := dyadic_mesh_factor p v hs.andE₁
  have meshRead : Γ ⊢[PRAAx] scalarAt data.mesh y ≐ b*m := hs.andE₂.andE₂.andE₂.eqTrans factor.andE₂
  have cut := right_cutoff_bounds a b hb
  have F2 : Γ ⊢[PRAAx] le (monus P N*(I*a)) (Q*(E*a+b*I)) :=
    fractional_remainder_against_ceiling data a b m k y cneg cpos meshRead factor.andE₁ ha hq
      cut.andE₂.andE₁ cut.andE₂.andE₂ hn.andE₁
  have exp : Γ ⊢[PRAAx] two*t ≐ w := by dsimp only [w,t]; ipra_ring
  have F3 : Γ ⊢[PRAAx] le (pw k (succ j)*pw E w) (pw I w*k) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 powF exp (.eqRefl _)))
      (congrMul (congrAp2 powF exp (.eqRefl _)) (.eqRefl _)) hn.andE₂
  have F4 : Γ ⊢[PRAAx] le (pw b j*pw (two*Db) w) (pw a j*pw β w) := (barrier_bounds a b j w Db ha).andE₂.andE₁
  have hDen := (integer_readback data b m k y cneg cpos meshRead).andE₁
  have V := positive_product k (fact k) cut.andE₁ (GammaEulerMesh.factorial_positive k)
  have hI : Γ ⊢[PRAAx] le one I := le_congr (.eqRefl _) hDen.eqSymm
    (positive_product _ _ (positive_product _ _ (totient_positive _ hq) V) (GammaEulerMesh.factorial_positive _))
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ (totient_positive _ hq) (le_trans hb ha)) (GammaEulerMesh.factorial_positive _))
      (GammaEulerMesh.factorial_positive _)
  have marg := margin a b H I E Q β Db P N G k j hb hI cut.andE₁ hH F1 F2 F3 F4 cut.andE₂.andE₁ hlow hhigh
  have hY : Γ ⊢[PRAAx] le one (b*Db*Q) := Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (unit_positive u)) hQ
  exact lower_radius (a*G) (b*Db*Q) a (b*H) hY (Common.one_le_mul _ _ hb hH)
    (by ipra_le 𝔞 a*𝔞 b*sl marg)

#print axioms margin
#print axioms density_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoDensity
