import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-!
# A bound and a Lipschitz bound for the head table

Let `c` be the pole and let the number `m` of rows satisfy `m ≤ 2^B`. Write
`rowCap q B = B·(count q + 1)·3^B`.

* `row_bounded`: for `|z - c| ≤ 1` the row `t ≤ 2^B` has absolute value at most `rowCap q B`.
* `plus_table_bounded`, `head_table_bounded`: for `|z - c| ≤ 1`,

      |plusTable(z)| ≤ m·rowCap q B,    |headTable(z)| ≤ m·rowCap q B.

* `head_circle_values`: for `|z - c| ≤ 1/2` the head table has that bound at every point
  `z + w/2` with `|w| = 1` (the object-level statement `evaluatedCircle` for the table translated
  to `z`).
* `head_table_lipschitz`: for canonical `z`, `w` with `|z - c| ≤ 1/2`, `|w - z| ≤ S/E` and
  `4·S ≤ E`,

      |headTable(w) - headTable(z)| ≤ 8·2·m·rowCap q B·S/E.

The bounds do not depend on the mesh `jm` of the logarithms, on the clock `l` of the weights or
on the degree `d`. The bound of a row uses `|log t| ≤ B` for `t ≤ 2^B`
(`NonprincipalHarmonicLogDyadicBound.negative_log_bounded`) and the bound `3^R` of the finite
exponential sum on the disk of radius `R`
(`GaussianPositiveExponentialMajorant.disk_bound`); it is far from the size of the head on the
circle of Newman's method and is intended only for the passage from a point of the circle to a
vertex of the mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (count subst_count)
open GaussianCoefficientNameBounds (subst_unit unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFubini (zero_body_sum)
open GaussianRationalHorner (canonical evaluate positive_product qadd qadd_canonical qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub subst_distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone_bounded)
open GaussianRationalTranslation (evaluate_congr translated translation_evaluation)
open GaussianReconstructionRoots (distance_zero_iff)
open QuarticTaylorCoefficientProgram (negativeLog)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedTaylorAnchorFold (reciprocal)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_unitCircle unitCircle)
open PrimeWindowNearOneDerivativeBound (circle_point)
open PrimeWindowNearOneVariation (difference_from_circle)
open PrimeWindowTowerCharactersPointwise (counterexample)
open PrimeWindowTowerHeadAgreement (progression_value_bounded)
open PrimeWindowTowerHeadTable
open PrimeWindowTowerModelTableSum (table_sum_distance valueBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound of one row on the disk of radius `1` about the pole. -/
def rowCap (q B : PTm n) : PTm n := (B*succ (count q))*pw (num 3) B

ipra_subst rowCap

/-- **One row on the unit disk about the pole.** -/
theorem row_bounded (q l jm d c z B i : PTm n)
    (hi : Γ ⊢[PRAAx] le (succ i) (unit B))
    (hz : Γ ⊢[PRAAx] distanceBounded z c one one) :
    Γ ⊢[PRAAx] bounded (evaluate (ap2 rowF i (headData q l jm d c)) z) (rowCap q B) one := by
  let t := succ i
  have ht : Γ ⊢[PRAAx] le one t := Common.one_le_succ i
  have first := bounded_product (logWeight l t) (progressionValue q t) B one (succ (count q)) one
    (le_refl one) (le_refl one) (log_weight_bound l t B hi) (progression_value_bounded q t)
  have inverse : Γ ⊢[PRAAx] bounded (reciprocal one t) one one :=
    NonprincipalTaylorWeightBounds.reciprocal_bounded_one (pw t one) (pw_one_le ht one)
  have coefficient : Γ ⊢[PRAAx] bounded (rowCoefficient q l t) (B*succ (count q)) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
      (bounded_product _ (reciprocal one t) _ (one*one) one one
        (positive_product _ _ (le_refl one) (le_refl one)) (le_refl one) first inverse)
  have argument : Γ ⊢[PRAAx] bounded (qmul (negativeLog jm t) (qsub z c)) B one :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
      (bounded_product (negativeLog jm t) (qsub z c) B one one one (le_refl one) (le_refl one)
        (NonprincipalHarmonicLogDyadicBound.negative_log_bounded jm t B ht hi) hz)
  have exponential := GaussianPositiveExponentialMajorant.disk_bound _ B d argument
  exact bound_congr
    ((evaluate_congr (row_at q l jm d c i) (.eqRefl z)).eqTrans
      (row_term_evaluation q l jm d c t z)).eqSymm
    (.eqRefl _) (one_mul one)
    (bounded_product (rowCoefficient q l t)
      (scalarSum (qmul (negativeLog jm t) (qsub z c)) d) (B*succ (count q)) one
      (pw (num 3) B) one (le_refl one) (le_refl one) coefficient exponential)

/-- **The sum of the rows on the unit disk about the pole.** -/
theorem plus_table_bounded (q l jm d c z B m : PTm n)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (hz : Γ ⊢[PRAAx] distanceBounded z c one one) :
    Γ ⊢[PRAAx] bounded (evaluate (plusTable q l jm d c m) z) (m*rowCap q B) one := by
  let y := headData q l jm d c
  let w := counterexample (qzero : PTm 2) (valueBody rowF) m (zero : PTm n) (pairT y z)
    (rowCap q B) one
  have e : inst2 (qzero : PTm 2) w (zero : PTm n) = qzero := by
    simp only [inst2, GaussianRationalHorner.subst_qzero]
  have row : (lt w m :: Γ) ⊢[PRAAx]
      distanceBounded (inst2 (qzero : PTm 2) w (zero : PTm n)) (evaluate (ap2 rowF w y) z)
        (rowCap q B) one := by
    rw [e]
    exact distance_symmetric _ _ _ _ (le_refl one)
      ((distance_zero_iff _ _ _ (le_refl one)).iffMpr
        (row_bounded q l jm d c z B w (le_trans Prf.hyp0 hm.wk) hz.wk))
  have total := table_sum_distance rowF row_lengths (qzero : PTm 2) m (zero : PTm n) y z
    (rowCap q B) one (le_refl one) row
  have moved := distance_congr (zero_body_sum m (zero : PTm n)) (.eqRefl _) (.eqRefl _)
    (.eqRefl _) total
  exact (distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_symmetric _ _ _ _ (le_refl one) moved)

/-- **The head table on the unit disk about the pole.** -/
theorem head_table_bounded (q l jm d c z B m : PTm n)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (hz : Γ ⊢[PRAAx] distanceBounded z c one one) :
    Γ ⊢[PRAAx] bounded (evaluate (headTable q l jm d c m) z) (m*rowCap q B) one :=
  bound_congr (head_table_evaluation q l jm d c m z).eqSymm (one_mul _) (one_mul one)
    (bounded_product minusOne (evaluate (plusTable q l jm d c m) z) one one (m*rowCap q B) one
      (le_refl one) (le_refl one) (bounded_negative _ one one (le_refl one) qone_bounded)
      (plus_table_bounded q l jm d c z B m hm hz))

/-- **The head table on the circles of radius `1/2` in the half disk.** For `|z - c| ≤ 1/2` the
head table is at most `m·rowCap q B` in absolute value at every point `z + w/2` with `|w| = 1`. -/
theorem head_circle_values (q l jm d c z B m : PTm n)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (near : Γ ⊢[PRAAx] distanceBounded z c one (two*one)) :
    Γ ⊢[PRAAx] evaluatedCircle (translated (headTable q l jm d c m) (d*one) z)
      (radiusPoint one (two*one)) (m*rowCap q B) one := by
  have hLen := head_table_length (Γ := Γ) q l jm d c m
  unfold evaluatedCircle
  ipra_enter [hc] with [hm,near,hLen] using
    [subst_unitCircle,subst_count,subst_length,subst_distanceBounded,subst_unit,
      subst_headTable,subst_rowCap]
  let w : PTm (n+1) := var 0
  let Δ := unitCircle w :: Γ.map Fm.shift
  let q' := Syn.shift q
  let l' := Syn.shift l
  let jm' := Syn.shift jm
  let d' := Syn.shift d
  let c' := Syn.shift c
  let B' := Syn.shift B
  let m' := Syn.shift m
  let Z := Syn.shift z
  let t := qmul (radiusPoint one (two*one)) w
  have hNear : Δ ⊢[PRAAx] distanceBounded (qadd Z t) c' one one :=
    circle_point Z w c' one (le_refl one) near hc
  have cap := head_table_bounded q' l' jm' d' c' (qadd Z t) B' m' hm hNear
  exact bound_congr
    (translation_evaluation (headTable q' l' jm' d' c' m') (d'*one) Z t hLen).eqSymm
    (.eqRefl _) (.eqRefl _) cap

/-- **The Lipschitz bound of the head table.** For canonical `z`, `w` with `|z - c| ≤ 1/2`,
`|w - z| ≤ S/E` and `2·(2·S) ≤ E`, the values of the head table at `w` and `z` differ by at most
`8·(2·m·rowCap q B)·S/E`. -/
theorem head_table_lipschitz (q l jm d c z w B m S E : PTm n)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (near : Γ ⊢[PRAAx] distanceBounded z c one (two*one))
    (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded w z S E)
    (hhalf : Γ ⊢[PRAAx] le (two*((two*one)*S)) E) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (headTable q l jm d c m) w) (evaluate (headTable q l jm d c m) z)
      (num 8*((two*one)*(m*rowCap q B))*S) E :=
  difference_from_circle (headTable q l jm d c m) (d*one) z w (two*one) S E (m*rowCap q B)
    (head_table_length q l jm d c m) hz hw
    (positive_product _ _ Common.one_le_two (le_refl one)) hE hstep hhalf
    (head_circle_values q l jm d c z B m hm near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadBound
