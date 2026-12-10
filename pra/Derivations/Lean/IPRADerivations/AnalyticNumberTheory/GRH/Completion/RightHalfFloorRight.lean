import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalPrescribedOrdinateCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalEulerRateReport
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart

/-!
# A stage-uniform lower bound of the stored principal table on `Re s ≥ 1 + 1/R`

Notation. `q ≥ 1`, `L ≥ 8`, `J` are arbitrary terms, `k_1 = prescribedStage q J L`,
`T = source q J (reportSplitStage q J L + 1)` the stored table of `(s − 1)·L(s, χ₀)` in the chart
anchored at `J`. `z = centeredVertex J S H i j` is the chart point of `s = i/S + (j/S − H)·√−1`
(arbitrary denominator `S ≥ 1`, box height `H ≤ J + 12`). `R ≥ 1` is an arbitrary term,
`RawCharacterDyadicRate.gap R i S` reads `S ≤ i ∧ (R+1)·S ≤ R·i`, i.e. `Re s ≥ 1 + 1/R`.

    `floorDenominator R = 8·R·PrincipalEulerHeadFloor.denominator R`,
    `PrincipalEulerHeadFloor.denominator R = 16·(2 + 4·2^R)`.

The chain (all links existed; they were combined only at the report clocks, where the result was
weakened to the stage-dependent report floor, and at the abscissa `1 + 1/E` of
`PrincipalPrescribedOrdinateCenter`):

* `PrincipalEulerRateReport.raw_head`: the literal Dirichlet head of ANY length `M ≥ length R` on
  ANY clocks `K, p ≥ bits R` has `|head| ≥ 1/(2·denominator R)` (finite Möbius inverse);
* `PrincipalDyadicPoleCorrection.corrected_of_head`: the pole-corrected prefix has
  `|U| ≥ 1/(4·R·denominator R)` (`|s − 1| ≥ 1/R`, boundary term `≤ 2/2^t`);
* `PrincipalPrescribedCofinalComparison.against_prescribed`: every later aligned prefix on clocks
  above two computed floors is within `cost q J/2^(k_1)` of the prescribed table value;
* `CountedDiskPrincipalSplitChart.source_value`: that value is `T(z)`.

The length and the clocks of the prefix are chosen inside the proof (they depend on `L` and on
the point); they do not occur in the statement.

## Results

* `floorDenominator`, `floor_denominator_positive`.
* `height_anchor`: `H + 4 ≤ anchor J` for `H ≤ J + 12`.
* `vertex_lower` (**the floor right of `1 + 1/R`**): for `gap R i S`, `i ≤ 4S`, `j ≤ 2·S·H`,
  `H ≤ J + 12`,

      `|T(z)| ≥ 1/floorDenominator R`

  under the single stage condition `cost q J · floorDenominator R ≤ 2^(k_1)` (`pay`), where
  `cost = PrincipalPrescribedCofinalComparison.cost` is a term in `q`, `J` only. The constant does
  not contain `L`, and `pay` is a LOWER bound on the stage.

Not proved here: nothing is assumed beyond the displayed hypotheses. The bound is exponentially
small in `R` (`denominator R` contains `2^R`); no attempt is made to obtain `ζ(2σ)/ζ(σ)`.
The region is `Re s ≤ 4` because the comparison with the prescribed table is stated on the
quarter-gap disk of the chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorRight

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalDyadicPoleCorrection (corrected_of_head)
open PrincipalEulerReportBudget (stage bits denominator_positive)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterDyadicRate (gap)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the floor right of `1 + 1/R`: `8·R·denominator R`. -/
def floorDenominator (R : PTm n) : PTm n := num 8*(R*PrincipalEulerHeadFloor.denominator R)

theorem floor_denominator_positive (R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (floorDenominator R) :=
  positive_product _ _ (Common.one_le_succ (num 7)) (positive_product _ _ hR (denominator_positive R))

/-- `H + 4 ≤ anchor J` for `H ≤ J + 12`. -/
theorem height_anchor (J H : PTm n) (h : Γ ⊢[PRAAx] le H (J+num 12)) :
    Γ ⊢[PRAAx] le (H+num 4) (anchor J) := by
  let x := J+num 12
  have hx : Γ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ _) (le_add_left (num 12) J)
  have sq := le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x hx)
  have twice : Γ ⊢[PRAAx] le (H+num 4) (two*x) := by
    dsimp only [x]
    ipra_le sl h + sl (zero_le J) + 8
  have grow : Γ ⊢[PRAAx] le (two*(x*x)) (num 1024*(x*x)) :=
    mul_le_mul_right (x*x) (le_of_eq_add (d := num 1022) (by ipra_ring))
  exact le_trans twice (le_trans (mul_le_mul_left two sq)
    (le_congr (.eqRefl _) (QuarticTaylorBudgets.anchor_eq_square J).eqSymm grow))

/-- **The floor of the stored principal table right of `1 + 1/R`.** At every vertex with
`Re s ≥ 1 + 1/R`, `Re s ≤ 4`, `|Im s| ≤ H ≤ J + 12`: `|T(z)| ≥ 1/floorDenominator R`, as soon as
`cost q J · floorDenominator R ≤ 2^(prescribedStage q J L)`. -/
theorem vertex_lower (q J L S H i j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hg : Γ ⊢[PRAAx] gap R i S) (hright : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorDenominator R)
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L)))
      (centeredVertex J S H i j)) one (floorDenominator R) := by
  let k := prescribedStage q J L
  let A := anchor J
  let z := centeredQuery J i S j (S*H) S
  let Den := PrincipalEulerHeadFloor.denominator R
  let D := two*Den
  let F := floorDenominator R
  let T := stage R
  let steps := T*R
  let t := PrincipalPrescribedCofinalComparison.shell q J L
  let X := PrincipalPrescribedCofinalComparison.length q J L steps
  let p := PrincipalPrescribedCofinalComparison.phaseFloor q J L steps i S j (S*H) S+(bits R+num 7)
  let K := PrincipalPrescribedCofinalComparison.weightFloor q J L p S+bits R
  have hDen := denominator_positive (Γ := Γ) R
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two hDen
  have hF : Γ ⊢[PRAAx] le one F := floor_denominator_positive R hR
  have ha : Γ ⊢[PRAAx] le S i := hg.andE₁
  have half : Γ ⊢[PRAAx] le S (two*i) := le_trans ha (le_of_eq_add (d := i) (by ipra_ring))
  -- the three bounds of the query
  have phase := vertex_ordinate_bound S H j hS hj
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate j (S*H) S)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator j (S*H)) S hS)
  have imag : Γ ⊢[PRAAx] bounded (ordinate j (S*H) S) H one :=
    bound_congr cancel (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate i S) (num 4)
      one :=
    bounded_radius_mono _ i S (num 4) one hS (le_refl one)
      (le_congr (Common.mul_one_right i).eqSymm (.eqRefl _) hright) (radius_bounded i S hS)
  have coord : Γ ⊢[PRAAx] bounded (coordinate i S j (S*H) S) (num 4+H) one :=
    bounded_sum_one real imag
  have hh := height_anchor J H hH
  have phaseA := bounded_radius_mono_one (le_trans (le_add_right H _) hh) phase
  have coordA := bounded_radius_mono_one (le_congr (add_comm H (num 4)) (.eqRefl A) hh) coord
  have quarter := bound_congr (query_eq_vertex J S H i j hS).eqSymm
    (PrincipalTaylorActiveAgreement.quarter_numerator J) (.eqRefl _)
    (PrincipalTaylorActiveRadius.centered_vertex_quarter_gap_extended J S H i j hS half hright
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj) hH)
  -- the prefix is long enough
  have span : Γ ⊢[PRAAx] le (unit (T*R)) X :=
    le_trans (unit_monotone (by
        change Γ ⊢[PRAAx] le steps (two*(t+steps))
        ipra_le 2*sl (zero_le t)+sl (zero_le steps)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*(t+steps))) hq))
  have hp7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have hpb : Γ ⊢[PRAAx] le (bits R) p := le_trans (le_add_right _ _) (le_add_left _ _)
  have hKb : Γ ⊢[PRAAx] le (bits R) K := le_add_left _ _
  have head := PrincipalEulerRateReport.raw_head R X q K p i S j (S*H) S hq hS hS hR hg hp7 hpb hKb
    span
  have low := corrected_of_head X q J K p i S j (S*H) R T D hq hp7 hS hR hg span hD
    (PrincipalEulerReportBudget.correction_budget R) head
  have cmp := PrincipalPrescribedCofinalComparison.against_prescribed q J L steps K p i S j (S*H) S
    hq hL hS hS ha phaseA coordA quarter (le_add_right _ _) (le_add_right _ _)
  have near := distance_radius_mono _ _ _ _ one F (unit_positive k) hF
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) cmp
  have high : Γ ⊢[PRAAx] lower
      (PrincipalTaylorSharedObservation.rawCorrected X q K p i S j (S*H) S A z) (one+one) F :=
    lower_weaken _ _ _ _ _ hF (positive_product _ _ Common.one_le_two (positive_product _ _ hR hD))
      (le_of_eq_add (d := zero) (by dsimp only [F, floorDenominator, D, Den]; ipra_ring)) low
  have value := lower_after_error _ _ one one F (le_refl one) hF high near
  exact lower_congr
    ((source_value q J L z).eqSymm.eqTrans
      (evaluate_congr (.eqRefl _) (query_eq_vertex J S H i j hS)))
    (.eqRefl _) (.eqRefl _) value

#print axioms vertex_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorRight
