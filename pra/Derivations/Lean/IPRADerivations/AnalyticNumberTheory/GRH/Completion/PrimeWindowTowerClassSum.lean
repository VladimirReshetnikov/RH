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
  let M := matrix weightBody
  let arg := parameters q c (weightData l K p a b u v den)
  let y := RetainedVaryingEulerCutoff.data q j c l K p a b u v den
  have rows : Γ ⊢[PRAAx] sum (columnBody M) X (pairT j arg) ≐ sum (shiftBody eulerBody) X y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    simp only [y,arg,Syn.shift,subst_pairT,subst_parameters,subst_weightData,
      RetainedVaryingEulerCutoff.subst_data]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let t := succ i
    let Δ := lt i (sh X)::Γ.map Fm.shift
    let x' := weightData (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let Z := entryWeight (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) t
    let y' := RetainedVaryingEulerCutoff.data (sh q) (sh j) (sh c) (sh l) (sh K) (sh p) (sh a)
      (sh b) (sh u) (sh v) (sh den)
    have hj' : Δ ⊢[PRAAx] lt (sh j) (count (sh q)) := by
      simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt hj).wk
    have left : Δ ⊢[PRAAx] inst2 (columnBody M) i (pairT (sh j) (parameters (sh q) (sh c) x')) ≐
        qmul Z (sample (sh q) (sh j) (sh c) t) :=
      (retained_column_entry weightBody i (sh j) (sh q) (sh c) x' hj').eqTrans
        (qmul_congr (weight_at (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i)
          (.eqRefl _))
    have right : Δ ⊢[PRAAx] qmul Z (sample (sh q) (sh j) (sh c) t) ≐
        inst2 (shiftBody eulerBody) i y' := by
      rw [inst2_shiftBody]
      exact (retained_row (sh q) (sh j) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
        (sh den) t).eqTrans
          (euler_body_at (sh q) (sh j) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
            (sh den) t).eqSymm
    exact left.eqTrans right
  exact rows

/-- The column of the principal character is the principal Euler prefix. -/
theorem principal_column_readback (q c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] column (matrix weightBody) (count q) X
        (parameters q c (weightData l K p a b u v den)) ≐
      eulerPrefix q l K p a b u v den X zero := by
  let M := matrix weightBody
  let arg := parameters q c (weightData l K p a b u v den)
  let y := orderData l zero zero (PrincipalRightVaryingConvolution.data q l K p a b u v den)
  have rows : Γ ⊢[PRAAx] sum (columnBody M) X (pairT (count q) arg) ≐
      sum (shiftBody eulerOrderBody) X y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    simp only [y,arg,Syn.shift,subst_pairT,subst_parameters,subst_weightData,subst_orderData,
      PrincipalRightVaryingConvolution.subst_data,PTm.subst_zero,subst_count]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let t := succ i
    let Δ := lt i (sh X)::Γ.map Fm.shift
    let x' := weightData (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let Z := entryWeight (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) t
    let R := qmul (logWeight (sh l) t)
      (unitDirichletRow (sh q) (sh K) (sh p) t (sh a) (sh b) (sh u) (sh v) (sh den))
    have left : Δ ⊢[PRAAx]
        inst2 (columnBody M) i (pairT (count (sh q)) (parameters (sh q) (sh c) x')) ≐ R :=
      (principal_column_entry weightBody i (sh q) (sh c) x').eqTrans
        ((qmul_congr (weight_at (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i)
          (.eqRefl _)).eqTrans
            (principal_row (sh q) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
              (sh den) t))
    have powerOne : Δ ⊢[PRAAx]
        qmul (GaussianRationalReciprocal.power (logSample (sh l) t) zero) R ≐ R :=
      (qmul_congr (power_zero _) (.eqRefl _)).eqTrans
        ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
    rw [inst2_shiftBody]
    exact left.eqTrans
      ((weighted_euler_body_at (Γ := Δ) (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
        (sh den) zero zero t).eqTrans powerOne).eqSymm
  exact rows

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
      (sum (progressionBody weightBody) X z) (X*(B*one)) (pw two s) := by
  intro z
  exact distance_congr
    (qadd_congr (.eqRefl _) (principal_column_readback q c l K p a b u v den X))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (class_sum_through_characters weightBody q c X (weightData l K p a b u v den) s B hq hc caps)

/-- The von Mangoldt weights below a cutoff `X ≤ 2^B` have absolute value at most `3·B`. -/
theorem von_mangoldt_caps (l K p a b u v den X B : PTm n)
    (hden : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] weightCaps weightBody X (weightData l K p a b u v den) (B*num 3) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_weightData,PTm.subst_mul,PTm.subst_num]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh X) := Prf.hyp0
  have hX' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
    simpa only [Δ,sh,Syn.shift,subst_unit] using (Order.shift_le hX).wk (ψ := lt i (sh X))
  have hden' : Δ ⊢[PRAAx] le one (sh den) := (Order.shift_one_le hden).wk
  have lw := log_weight_bound (sh l) (succ i) (sh B) (le_trans hi hX')
  have ph := weight_bounded_three (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i hden'
  have prod := bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) lw ph
  exact bound_congr
    (weight_at (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i).eqSymm
    (.eqRefl _) (one_mul one) prod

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
