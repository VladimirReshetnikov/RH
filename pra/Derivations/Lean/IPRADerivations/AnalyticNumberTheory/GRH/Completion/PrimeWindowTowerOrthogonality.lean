import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerCharacterFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicSum

/-!
# Weighted character orthogonality on the residue class one, for an arbitrary weight

Let `w` be a weight program with Gaussian rational values `w(i, x)` and let `q ≥ 1`. The generated
character table of level `q` has `count q` nonprincipal characters; the principal character is the
additional slot `count q`. With `characterColumn q p t`, the sum over all `count q + 1` slots of the
character samples at the integer `t` and phase precision `p`, this module proves:

* `weighted_column_against_progression`: if `|w(i, x)| ≤ B` for `i < X`, then

      Σ_{i<X} w(i,x) · characterColumn q p (i+1)

  is within `X·B / 2^s` of `Σ_{i<X} w(i,x) · progressionValue q (i+1)`, where
  `progressionValue q t` is `count q + 1` if `t ≡ 1 (mod q)` and `0` otherwise. The phase precision
  `p` must be at least `phasePrecisionFloor (columnPrecision q s)`.
* `character_split`: the first sum is exactly the sum over the nonprincipal slots `j < count q` of
  the columns `Σ_{i<X} w(i,x) · χ_j(i+1)`, plus the principal column
  `Σ_{i<X} w(i,x) · [gcd(i+1, q) = 1]`.
* `retained_column_entry`, `principal_column_entry`: the entries of those columns.
* `class_sum_through_characters`: the two statements combined.

The weight is arbitrary; no estimate for an individual character sum is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerOrthogonality

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count subst_count)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnBody columnFirst column_entry column_first_succ)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterColumnCancellation (columnPrecision subst_columnPrecision)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_retained
  augmented_sample_principal)
open RetainedCharacterProgressionColumn (progressionValue subst_progressionValue
  column_against_progression)
open PrimeRemainderEulerCharacterFubini (parameters subst_parameters matrix matrix_at
  weightedColumnBody weighted_column_at character_first_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The weight at the index `i` times the scaled indicator of the class one at the integer
`i + 1`. The packed argument is `parameters q p x`. -/
def progressionBody (w : PTm 2) : PTm 2 :=
  let z := var 1
  qmul (inst2 w (var 0) (sndT z)) (progressionValue (fstT (fstT z)) (succ (var 0)))

theorem progression_body_at (w : PTm 2) (i q p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (progressionBody w) i (parameters q p x) ≐
      qmul (inst2 w i x) (progressionValue q (succ i)) := by
  let z := parameters q p x
  have pair : Γ ⊢[PRAAx] fstT z ≐ pairT q p := fst_pair _ _
  have read : Γ ⊢[PRAAx] progressionValue (fstT (fstT z)) (succ i) ≐
      progressionValue q (succ i) := by
    ipra_congr (progressionValue (var 0) (var 1) : PTm 2)
      with [(congrFst pair).eqTrans (fst_pair _ _),.eqRefl _] using [subst_progressionValue]
  have e : Syn.subst ![i,z] (Syn.subst ![var 0,sndT (var 1)] w) = inst2 w i (sndT z) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![i,z] (progressionBody w) ≐ _
  simp only [progressionBody,inst2,subst_qmul,subst_progressionValue,subst_fstT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,e]
  exact qmul_congr (congrInst2 w (.eqRefl i) (snd_pair (pairT q p) x)) read

/-- Every weight below the cutoff `X` has absolute value at most `B`. -/
def weightCaps (w : PTm 2) (X x B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift X) ⟶ bounded (inst2 w (var 0) (Syn.shift x)) (Syn.shift B) one)

/-- **Weighted orthogonality.** The weighted sum of the full character columns differs from the
weighted sum over the class one, scaled by the number of characters, by at most `X·B / 2^s`. -/
theorem weighted_column_against_progression (w : PTm 2) (q p X x s B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p)
    (caps : Γ ⊢[PRAAx] weightCaps w X x B) :
    Γ ⊢[PRAAx] distanceBounded (sum (weightedColumnBody w) X (parameters q p x))
      (sum (progressionBody w) X (parameters q p x)) (X*(B*one)) (pw two s) := by
  refine sum_distance (weightedColumnBody w) (progressionBody w) X _ _ (B*one) (pw two s)
    (unit_positive s) (.allI (.impI ?_))
  let q' := Syn.shift q
  let p' := Syn.shift p
  let x' := Syn.shift x
  let s' := Syn.shift s
  let B' := Syn.shift B
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
  have cap : Δ ⊢[PRAAx] bounded (inst2 w i x') B' one := caps.allOpen.wk.impE Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q' s')) p' := by
    simpa only [Δ,p',q',s',Syn.shift,phasePrecisionFloor,subst_columnPrecision,PTm.subst_add,
      PTm.subst_num] using (Order.shift_le hp).wk (ψ := lt i (Syn.shift X))
  have col := column_against_progression q' p' (succ i) s' hq' (Common.one_le_succ i) hp'
  have term := distance_mul_left_one (unit_positive s') cap col
  have left := weighted_column_at (Γ := Δ) w i q' p' x'
  have right := progression_body_at (Γ := Δ) w i q' p' x'
  have e := distance_congr left.eqSymm right.eqSymm (.eqRefl (B'*one)) (.eqRefl (pw two s')) term
  simpa only [Δ,i,q',p',x',s',B',Syn.shift,subst_parameters,pw,subst_ap2,PTm.subst_succ,
    PTm.subst_zero,PTm.subst_mul] using e

/-- **The principal character apart.** The weighted sum of the full character columns is the sum
of the `count q` nonprincipal columns plus the principal column. -/
theorem character_split (w : PTm 2) (q p X x : PTm n) :
    Γ ⊢[PRAAx] sum (weightedColumnBody w) X (parameters q p x) ≐
      qadd (columnFirst (matrix w) X (count q) (parameters q p x))
        (column (matrix w) (count q) X (parameters q p x)) :=
  (character_first_eq w q p X x).eqSymm.eqTrans
    (column_first_succ (matrix w) X (count q) (parameters q p x))

/-- An entry of a nonprincipal column: the weight times the character sample. -/
theorem retained_column_entry (w : PTm 2) (i j q p x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q)) :
    Γ ⊢[PRAAx] inst2 (columnBody (matrix w)) i (pairT j (parameters q p x)) ≐
      qmul (inst2 w i x) (sample q j p (succ i)) :=
  (column_entry (matrix w) i j _).eqTrans ((matrix_at w i j q p x).eqTrans
    (qmul_congr (.eqRefl _) (augmented_sample_retained q p (succ i) j hj)))

/-- An entry of the principal column: the weight times the principal slot of the table. -/
theorem principal_column_entry (w : PTm 2) (i q p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (matrix w)) i (pairT (count q) (parameters q p x)) ≐
      qmul (inst2 w i x) (augmentedSample q p (succ i) (count q)) :=
  (column_entry (matrix w) i (count q) _).eqTrans (matrix_at w i (count q) q p x)

/-- **Orthogonality with the principal character apart.** The sum of the nonprincipal character
columns plus the principal column differs from the weighted sum over the class one, scaled by the
number of characters, by at most `X·B / 2^s`. -/
theorem class_sum_through_characters (w : PTm 2) (q p X x s B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p)
    (caps : Γ ⊢[PRAAx] weightCaps w X x B) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd (columnFirst (matrix w) X (count q) (parameters q p x))
        (column (matrix w) (count q) X (parameters q p x)))
      (sum (progressionBody w) X (parameters q p x)) (X*(B*one)) (pw two s) :=
  distance_congr (character_split w q p X x) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (weighted_column_against_progression w q p X x s B hq hp caps)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerOrthogonality
