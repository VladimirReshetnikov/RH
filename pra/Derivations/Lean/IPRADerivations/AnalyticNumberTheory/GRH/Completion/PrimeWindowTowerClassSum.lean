import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerOrthogonality
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderComplexFiniteEuler

/-!
# The von Mangoldt sum over the class one through the characters of the level

The weight is `entryWeight l K p a b u v den t`, the sampled value of `Λ(t)·t^(-s)` at the complex
point `s = a/b + i·(u-v)/den`: the logarithm is read on the mesh `l`, the real power is rounded at
`2^(-K)`, and the phase has precision `p`. For a level `q ≥ 1`, a cutoff `X` and the character
phase precision `c`:

* `retained_column_readback`: the column of the nonprincipal character `j < count q` is the
  finite Euler head `eulerHead q j c l K p a b u v den X`, the sum of `Λ(t)·χ_j(t)·t^(-s)` over
  `1 ≤ t ≤ X`.
* `principal_column_readback`: the column of the principal character is the principal prefix
  `eulerPrefix q l K p a b u v den X zero`, the same sum restricted to `gcd(t, q) = 1`.
* `class_euler_sum`: the sum of the nonprincipal columns plus the principal prefix differs by at
  most `X·B / 2^s` from the sum of `Λ(t)·t^(-s)·progressionValue q t` over `1 ≤ t ≤ X`, that is,
  from `count q + 1` times the sum over `t ≡ 1 (mod q)`. Here `B` bounds the weights
  (`weightCaps`), and `c` is at least `phasePrecisionFloor (columnPrecision q s)`.
* `von_mangoldt_caps`, `class_euler_sum_capped`: for `X ≤ 2^B` and a positive denominator `den`
  the weights are bounded by `3·B`, so the error is at most `3·B·X / 2^s` with no hypothesis on
  the weights.

The point `s` is arbitrary: no condition on its real part is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelCharacterSamples (sample)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weightedPhase)
open CorrectedCharacterScheduledTail (weight_bounded_three)
open GeneratedExponentTables (count subst_count)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalReciprocal (bounded_product bound_congr)
open RetainedPrimePowerConvolution (log_weight_bound)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalReciprocal (power_zero qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnBody columnFirst)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_principal)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedVaryingEulerCutoff (eulerBody euler_body_at)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open RetainedVaryingEulerProduct (eulerHead)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalRightVaryingConvolution (eulerOrderBody weighted_euler_body_at)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorCommonHead (unitSample)
open PrimeRemainderEulerCharacterFubini (parameters subst_parameters matrix)
open PrimeRemainderComplexFiniteEuler (entryWeight weightData subst_weightData weightBody weight_at
  retained_row)
open PrimeWindowTowerOrthogonality (class_sum_through_characters principal_column_entry
  progressionBody progression_body_at retained_column_entry weightCaps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem principal_row (q c l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] qmul (entryWeight l K p a b u v den t) (augmentedSample q c t (count q)) ≐
      qmul (logWeight l t) (unitDirichletRow q K p t a b u v den) :=
  (qmul_congr (.eqRefl _) (augmented_sample_principal q c t)).eqTrans
    ((qmul_associative (logWeight l t) (weightedPhase K p a b u v den t) (unitSample q t)).eqTrans
      (qmul_congr (.eqRefl _) (qmul_commutative _ _)))

/-- The column of a nonprincipal character is its finite Euler head. -/
theorem retained_column_readback (q c l K p a b u v den X j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q)) :
    Γ ⊢[PRAAx] column (matrix weightBody) j X (parameters q c (weightData l K p a b u v den)) ≐
      eulerHead q j c l K p a b u v den X := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ ?_
  ipra_enter [_hi] with [hj' := hj]
  rw [← GaussianRationalFubini.column_body_at, inst2_shiftBody]
  exact ((retained_column_entry weightBody (var 0) _ _ _ _ hj').eqTrans
    (qmul_congr (weight_at _ _ _ _ _ _ _ _ (var 0)) (.eqRefl _))).eqTrans
    ((retained_row _ _ _ _ _ _ _ _ _ _ _ (succ (var 0))).eqTrans
      (euler_body_at _ _ _ _ _ _ _ _ _ _ _ (succ (var 0))).eqSymm)

/-- The column of the principal character is the principal Euler prefix. -/
theorem principal_column_readback (q c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] column (matrix weightBody) (count q) X
        (parameters q c (weightData l K p a b u v den)) ≐
      eulerPrefix q l K p a b u v den X zero := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ ?_
  ipra_enter [_hi]
  rw [← GaussianRationalFubini.column_body_at, inst2_shiftBody]
  exact ((principal_column_entry weightBody (var 0) _ _ _).eqTrans
    ((qmul_congr (weight_at _ _ _ _ _ _ _ _ (var 0)) (.eqRefl _)).eqTrans
      (principal_row _ _ _ _ _ _ _ _ _ _ (succ (var 0))))).eqTrans
    ((weighted_euler_body_at _ _ _ _ _ _ _ _ _ zero zero (succ (var 0))).eqTrans
      ((qmul_congr (power_zero _) (.eqRefl _)).eqTrans
        ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _))))).eqSymm

/-- An entry of the progression side: the von Mangoldt weight times the scaled indicator of the
class one. -/
theorem progression_entry (q c l K p a b u v den i : PTm n) :
    Γ ⊢[PRAAx] inst2 (progressionBody weightBody) i
        (parameters q c (weightData l K p a b u v den)) ≐
      qmul (entryWeight l K p a b u v den (succ i)) (progressionValue q (succ i)) :=
  (progression_body_at weightBody i q c _).eqTrans
    (qmul_congr (weight_at l K p a b u v den i) (.eqRefl _))

/-- **The orthogonality identity for the von Mangoldt sum.** The nonprincipal Euler heads, summed
over the characters of the level, plus the principal Euler prefix, differ from the von Mangoldt sum
over the class one, scaled by the number of characters, by at most `X·B / 2^s`. -/
theorem class_euler_sum (q c l K p a b u v den X s B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) c)
    (caps : Γ ⊢[PRAAx] weightCaps weightBody X (weightData l K p a b u v den) B) :
    let z := parameters q c (weightData l K p a b u v den)
    Γ ⊢[PRAAx] distanceBounded
      (qadd (columnFirst (matrix weightBody) X (count q) z)
        (eulerPrefix q l K p a b u v den X zero))
      (sum (progressionBody weightBody) X z) (X*(B*one)) (pw two s) :=
  distance_congr
    (qadd_congr (.eqRefl _) (principal_column_readback q c l K p a b u v den X))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (class_sum_through_characters weightBody q c X (weightData l K p a b u v den) s B hq hc caps)

/-- The von Mangoldt weights below a cutoff `X ≤ 2^B` have absolute value at most `3·B`. -/
theorem von_mangoldt_caps (l K p a b u v den X B : PTm n)
    (hden : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] weightCaps weightBody X (weightData l K p a b u v den) (B*num 3) := by
  ipra_enter [hi] with [hden' := hden, hX' := hX]
  exact bound_congr (weight_at _ _ _ _ _ _ _ _ (var 0)).eqSymm (.eqRefl _) (one_mul one)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
      (log_weight_bound _ (succ (var 0)) _ (le_trans hi hX'))
      (weight_bounded_three _ _ _ _ _ _ _ (var 0) hden'))

/-- **The orthogonality identity with the weights bounded.** For a cutoff `X ≤ 2^B` the error of
`class_euler_sum` is at most `3·B·X / 2^s`; no hypothesis on the weights remains. -/
theorem class_euler_sum_capped (q c l K p a b u v den X s B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hden : Γ ⊢[PRAAx] le one den)
    (hX : Γ ⊢[PRAAx] le X (unit B))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) c) :
    let z := parameters q c (weightData l K p a b u v den)
    Γ ⊢[PRAAx] distanceBounded
      (qadd (columnFirst (matrix weightBody) X (count q) z)
        (eulerPrefix q l K p a b u v den X zero))
      (sum (progressionBody weightBody) X z) (X*((B*num 3)*one)) (pw two s) :=
  class_euler_sum q c l K p a b u v den X s (B*num 3) hq hc
    (von_mangoldt_caps l K p a b u v den X B hden hX)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerClassSum
