import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerLeftRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianWeightedSumTransfer
import IPRADerivations.DiophantineNumberTheory.KhinchinConvergence

/-!
# The head table times the kernel, left of the line `Re w = X/Us`

Notation of `PrimeWindowTowerLeftRows`: `w` is a point of the unit circle with `Re w < X/Us`
(`shallow X Us w`), `z = c + w/X`, and the kernel is `Q = kernelTable p l d (circleCutoff p l d T)`.
The head table `Hd = headTable q lh jm i c L` has the rows `t ≤ L`, with `L ≤ 2^B`.

* `row_coefficient_bounded`: the coefficient `Λ(t)·[t ≡ 1 mod q]·(count q + 1)/t` of a row is at most
  `B·(count q + 1)/t` in absolute value.
* `head_shallow`: `|Hd(z)·Q(w)| ≤ headCap q B = 2·B·(count q + 1)·(1 + B)`.
* `displaced_head_shallow`: the same bound for `(z - c)·Hd(z)·Q(w)`.

Every row times the kernel is at most `2·B·(count q + 1)/t` by `row_absorbed`, and
`Σ_{t ≤ L} 1/t ≤ 1 + B`. The bound is a polynomial in `B` and the number of characters; it does not
contain the factor `3^B` of `PrimeWindowTowerHeadBound.head_table_bounded`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.Analysis.Products (fact)
open GeneratedExponentTables (count subst_count)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalExponentialTail (lastIndex subst_lastIndex)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product bounded_product_one
  qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open QuarticTaylorCoefficientProgram (negativeLog)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedTaylorAnchorFold (reciprocal)
open PrimeRemainderCauchyScaledCircle (subst_unitCircle unitCircle)
open PrimeWindowTowerContourFunction (circlePoint circle_point_near)
open PrimeWindowTowerExponentReading
open PrimeWindowTowerHeadAgreement (progression_value_bounded)
open PrimeWindowTowerHeadTable
open PrimeWindowTowerKernel (kernelTable subst_kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius subst_circleCap
  subst_circleCutoff subst_circleRadius)
open PrimeWindowTowerKernelSquare (kernelCap subst_kernelCap)
open PrimeWindowTowerLeftRows
open PrimeWindowTowerModelTableSum (valueBody)
open PrimeWindowTowerTailSumTransfer (weightedRows weighted_sum_bound)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst circlePoint

/-- The bound for the head table times the kernel. -/
def headCap (q B : PTm n) : PTm n := (two*(B*succ (count q)))*(one+B)

/-- **The coefficient of a row.** -/
theorem row_coefficient_bounded (q lh t B : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hB : Γ ⊢[PRAAx] le t (pw two B)) :
    Γ ⊢[PRAAx] bounded (rowCoefficient q lh t) (B*succ (count q)) t := by
  have first := bounded_product_one (log_weight_bound lh t B hB) (progression_value_bounded q t)
  have inverse : Γ ⊢[PRAAx] bounded (reciprocal one t) one t :=
    bound_congr (.eqRefl _) (.eqRefl _) (pw_one t)
      (GaussianRationalDivisionByNatural.inverse_bound (pw t one) (pw_one_le ht one))
  exact bound_congr (.eqRefl _) (Common.mul_one_right _) (one_mul t)
    (bounded_product _ _ _ _ _ _ (le_refl one) ht first inverse)

section Head

variable (p l d T X w Us B q lh J jm c₀ L i : PTm n)

/-- One row of the head times the kernel, over the denominator `L!`. -/
theorem weighted_row (o : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w)
    (ho : Γ ⊢[PRAAx] lt o L) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (next : Γ ⊢[PRAAx] le (d*logTop c₀ L) (succ l*(X*logBottom c₀ L)))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (inst2 (valueBody rowF) o
          (pairT (headData q lh jm i (centeredVertex J one zero one zero)) (circlePoint J X w)))
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      ((two*(B*succ (count q)))*inst2 hB o (fact L)) (fact L) := by
  let t := succ o
  let Z := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  have ht : Γ ⊢[PRAAx] le one t := Common.one_le_succ o
  have row := row_absorbed p l d T X w Us B J jm c₀ t L i hd hX hUs hu side ht ho hLB next curvature
    shift wide radius hi pay
  have coefficient := row_coefficient_bounded q lh t B ht (le_trans ho hLB)
  have raw := bounded_product _ _ _ _ _ _ ht (le_refl one) coefficient row
  have whole : Γ ⊢[PRAAx] fact L ≐ t*quo (fact L) t :=
    DiophantineNumberTheory.KhinchinConvergence.fact_dvd ht ho
  have body : inst2 hB o (fact L) = quo (fact L) t := by simp [hB, inst2, t]
  rw [body]
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ ht (le_refl one))
    (factorial_positive L) ?_
    (bound_congr
      ((qmul_associative _ _ Z).eqSymm.eqTrans
        (qmul_congr (row_value_at q lh jm i _ o _).eqSymm (.eqRefl Z)))
      (.eqRefl _) (.eqRefl _) raw)
  ipra_le 0 with (2*(𝔞 B*(𝔞 (count q)+1)))*natEq whole

/-- **The head table times the kernel.** -/
theorem head_shallow (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (next : Γ ⊢[PRAAx] le (d*logTop c₀ L) (succ l*(X*logBottom c₀ L)))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (evaluate (headTable q lh jm i (centeredVertex J one zero one zero) L) (circlePoint J X w))
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) (headCap q B) one := by
  let c := centeredVertex J one zero one zero
  let z := circlePoint J X w
  let Z := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  let C := two*(B*succ (count q))
  let F := fact L
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have rows : Γ ⊢[PRAAx] weightedRows (valueBody rowF) hB L (pairT (headData q lh jm i c) z) F Z C F := by
    unfold weightedRows
    simp only [C, F, Z, z, c]
    ipra_enter [ho] with [hd, hX, hUs, hu, side, hLB, next, curvature, shift, wide, radius, hi, pay]
      using [subst_unitCircle, subst_shallow, subst_logTop, subst_logBottom, subst_circleRadius,
        subst_lastIndex, subst_kernelCap, subst_circleCap, subst_circleCutoff, subst_kernelTable,
        subst_circlePoint, subst_count, subst_headData, ChangedLevelGridMesh.subst_centeredVertex,
        GaussianRationalHorner.subst_evaluate, fact]
    exact weighted_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hX hUs hu side ho hLB next curvature
      shift wide radius hi pay
  have total := weighted_sum_bound (valueBody rowF) hB L _ F Z C F hF rows
  have harmonic : Γ ⊢[PRAAx] le (S L F) ((one+B)*F) := RationalHarmonicDyadicUpper.upper L B F hLB
  have plus : Γ ⊢[PRAAx] bounded (qmul (evaluate (plusTable q lh jm i c L) z) Z) (headCap q B) one := by
    refine bounded_radius_mono _ _ _ _ _ hF (le_refl one) ?_
      (bound_congr (qmul_congr (plus_table_evaluation q lh jm i c L z).eqSymm (.eqRefl Z))
        (.eqRefl _) (.eqRefl _) total)
    have harmonic' : Γ ⊢[PRAAx] le (ap2 (sumF hB) L F) ((one+B)*F) := harmonic
    change Γ ⊢[PRAAx] le ((C*ap2 (sumF hB) L F)*one) ((C*(one+B))*F)
    ipra_le 𝔞 C*sl harmonic'
  exact bound_congr
    ((qmul_associative _ _ Z).eqSymm.eqTrans
      (qmul_congr (head_table_evaluation q lh jm i c L z).eqSymm (.eqRefl Z)))
    (one_mul _) (.eqRefl _)
    (bounded_product_one (bounded_negative _ one one (le_refl one) qone_bounded) plus)

/-- **The displacement times the head table times the kernel.** -/
theorem displaced_head_shallow (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (next : Γ ⊢[PRAAx] le (d*logTop c₀ L) (succ l*(X*logBottom c₀ L)))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
          (evaluate (headTable q lh jm i (centeredVertex J one zero one zero) L)
            (circlePoint J X w)))
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) (headCap q B) one :=
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX
  bound_congr (qmul_associative _ _ _).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one
      (bounded_radius_mono_den (le_refl one) hX1 (circle_point_near J X w hX1 hu))
      (head_shallow p l d T X w Us B q lh J jm c₀ L i hd hX hUs hu side hLB next curvature shift wide
        radius hi pay))

end Head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftHead
