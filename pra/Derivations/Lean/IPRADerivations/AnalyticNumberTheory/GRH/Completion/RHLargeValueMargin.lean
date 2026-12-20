import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueRecentre
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalOrdinate
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The margin point of a node: position, floor, and the offset of the node

Notation. `P = source q J (reportSplitStage q J L + 1)` is the stored table of
`(s - 1)·L(s, χ₀)` in the evaluator chart of `J` (`P(z)` is the value at `s = A_J + z`,
`A_J = anchor J`). For a point `z` of that chart write `b = rawDen z`,
`a = realNumerator (anchor J) z` (so `Re s = a/b`), `t` for the ordinate of `s`
(`|t| = height tp tn / b`), and `T = H + 4`. The **margin point** of `z` is

  `m = marginPoint J H z = centeredVertex J b T b v`,   `v = row b T tp tn`,

the point `s = 1 + it` on the same horizontal line (`CountedDiskPrincipalPhysicalCoordinates`).
It is defined when `|t| ≤ T` (hypothesis `box`, which `chart_height` derives at every chart point
of the report scan).

Proved (arbitrary terms; `1 ≤ q`, `8 ≤ L`, `H ≤ J + 8` as displayed):

* `margin_canonical`, `margin_inner`: `m` is canonical and lies in the inner disk
  `|z| ≤ (8A_J - 3)/8` of the table;
* `margin_radius`: the sharper bound `|m| ≤ (40A_J - 39)/40 = A_J - 1 + 1/40`
  (`(A_J - 1)² + t² ≤ (A_J - 1 + 1/40)²` because `20 t² ≤ A_J - 1`);
* `margin_cap`: hence the cap `|P(m + w)| ≤ normCap q J` for `|w| ≤ 24/40 = 3/5`
  (`RHLargeValueRecentre.recentred_cap`: `A_J - 39/40 + 24/40 = A_J - 3/8`);
* `margin_lower`: the floor at the margin point,

    `|P(m)| ≥ 3/(E + 12 q)`,   `E = PrincipalPrescribedOrdinateCenter.denominator q J T (rate q J)`,

  under the stage payment `cost q J · E ≤ 2^(prescribedStage q J L)` (hypothesis `pay`). No guard
  of the node is used: if `|t| ≥ 1/R` (`R = rate q J`) this is
  `CountedDiskPrincipalOrdinateBand.stored_lower_extended` (`3/E`); if `|t| ≤ 1/R` the point `m`
  is within `1/R` of `s = 1` and `CountedDiskPrincipalUniformPole.stored_lower` gives `2/(8q)`;
* `node_offset`, `node_readback`: `|z - m| ≤ |a - b|/b`, and `m + (z - m) = z` for canonical `z`;
* `node_half`: if `b ≤ 2a` and `a ≤ b` (`1/2 ≤ Re s ≤ 1`), then `|z - m| ≤ 1/2`.

Not proved here: the stage payment `pay` is a hypothesis of `margin_lower` (it is derived for the
report parameters by `CountedDiskPrincipalPhysicalBudget.center_payment`); `box`, the radius `hz`
of `z` and the two abscissa bounds are hypotheses of the statements that display them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open ComplexLogarithmRemainder (code normSq normSq_code)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalOrdinateBand (width rate stored_lower_extended)
open CountedDiskPrincipalPhysicalCoordinates (row row_coordinates horizontal_distance)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded qsub)
open GaussianPolynomialDisk (diskCap)
open PrincipalPoleOrdinateFloor (height)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (innerNumerator normCap)
open PrincipalTaylorActiveRadius (three_le_eight_anchor centered_vertex_three_eighths_gap_extended)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_eq_square anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RetainedAxisGridDistance (axisDisplacement distance_to_axis)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RHLargeValueRecentre (recentredTable recentred_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The margin point of `z`: the point `1 + it` of the evaluator chart on the horizontal line of
`z`, at the denominator of `z` and in the ordinate box of height `H + 4`. -/
def marginPoint (J H z : PTm n) : PTm n :=
  centeredVertex J (rawDen z) (H+num 4) (rawDen z)
    (row (rawDen z) (H+num 4) (imaginaryPositive z) (imaginaryNegative z))

/-! ### The radius of a vertex on the line one -/

theorem thirty_nine_le (J : PTm n) : Γ ⊢[PRAAx] le (num 39) (num 40*anchor J) := by
  ipra_le! with [anchor_positive (Γ := Γ) J]

/-- A vertex on the line one, at an ordinate `|t| ≤ H ≤ J + 12`, has norm at most
`A_J - 1 + 1/40`. -/
theorem line_one_radius (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H S j) (monus (num 40*anchor J) (num 39)) (num 40) := by
  have grow : Γ ⊢[PRAAx] le (num 20*(H*H)) (monus (anchor J) one) := by
    ipra_le! with [Common.mul_le_mul hH hH, anchor_eq_square (Γ := Γ) J,
      eq_add_of_le (anchor_positive (Γ := Γ) J)]
  have diff : Γ ⊢[PRAAx] monus (num 40*anchor J) (num 39) ≐ num 40*monus (anchor J) one+one := by
    apply deriveNat
    have ex := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
    have eb := natEq (eq_add_of_le (thirty_nine_le (Γ := Γ) J))
    ipra_simps; linear_combination 40*ex - eb
  have imag : Γ ⊢[PRAAx] le (normSq (code (ZT.ofNat zero) ⟨j, S*H⟩)) ((S*H)*(S*H)) := by
    ipra_le 𝔞 j*sl hj using
      simp only [normSq_code, ZT.toZ_ofNat]; simp only [ZT.toZ]; ipra_simps; ring
  have en : Γ ⊢[PRAAx] normSq (vertexNumerator J S H S j) ≐
      (S*monus (anchor J) one)*(S*monus (anchor J) one) + normSq (code (ZT.ofNat zero) ⟨j, S*H⟩) := by
    apply deriveNat
    have ex := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
    ipra_simps; simp only [vertexNumerator, normSq_code, ZT.toZ_ofNat]; simp only [ZT.toZ]
    ipra_simps; rw [ex]; ring
  refine bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 39))
    (centered_vertex_represents J S H S j hS) ?_
  ipra_le! with [congrMul en (.eqRefl (num 40*num 40)),
    congrMul (congrMul diff diff) (.eqRefl (S*S)), mul_le_mul_right (S*S) grow, imag]

/-! ### The margin point -/

section Margin

variable (q J L H z : PTm n)

/-- The row of the margin point is a row of the box of height `H + 4`. -/
theorem margin_row
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4))) :
    Γ ⊢[PRAAx] le (row (rawDen z) (H+num 4) (imaginaryPositive z) (imaginaryNegative z))
      (two*(rawDen z*(H+num 4))) :=
  (row_coordinates (rawDen z) (H+num 4) (imaginaryPositive z) (imaginaryNegative z) box).andE₁

theorem margin_canonical : Γ ⊢[PRAAx] canonical (marginPoint J H z) :=
  canonical_pair _ _ (normalize_well_formed _ _ (raw_den_positive z))
    (normalize_well_formed _ _ (raw_den_positive z))

theorem box_height (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx] le (H+num 4) (J+num 12) := by
  ipra_le sl hH

/-- The margin point lies in the inner disk of the table. -/
theorem margin_inner (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4))) :
    Γ ⊢[PRAAx] bounded (marginPoint J H z) (innerNumerator J) (num 8) :=
  centered_vertex_three_eighths_gap_extended J (rawDen z) (H+num 4) (rawDen z) _ (raw_den_positive z)
    (by ipra_le!) (by ipra_le!)
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm _ _)) (margin_row H z box))
    (box_height J H hH)

/-- `|m| ≤ A_J - 1 + 1/40`. -/
theorem margin_radius (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4))) :
    Γ ⊢[PRAAx] bounded (marginPoint J H z) (monus (num 40*anchor J) (num 39)) (num 40) :=
  line_one_radius J (rawDen z) (H+num 4) _ (raw_den_positive z) (margin_row H z box) (box_height J H hH)

/-- `(A_J - 39/40) + 24/40 = A_J - 3/8`. -/
theorem margin_fit :
    Γ ⊢[PRAAx] le ((monus (num 40*anchor J) (num 39)+num 24)*num 8) (innerNumerator J*num 40) := by
  unfold innerNumerator
  ipra_le! with [eq_add_of_le (thirty_nine_le (Γ := Γ) J),
    eq_add_of_le (three_le_eight_anchor (Γ := Γ) J)]

/-- **The cap about the margin point.** `|P(m + w)| ≤ normCap q J` for `|w| ≤ 24/40`. -/
theorem margin_cap (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4))) :
    Γ ⊢[PRAAx] diskCap (recentredTable q J k (marginPoint J H z)) (num 24) (num 40) (normCap q J) one :=
  recentred_cap q J k _ _ (num 24) (num 40) hq (Common.one_le_succ (num 39))
    (margin_radius J H z hH box) (margin_fit J)

end Margin

/-! ### The floor at the margin point -/

/-- A vertex of the line one whose ordinate is within `1/R` of zero is within `1/R` of `s = 1`. -/
theorem axis_at_row (J b H j R : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hR : Γ ⊢[PRAAx] le one R)
    (small : Γ ⊢[PRAAx] le (R*height j (b*H)) b) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J b H b j) (centeredVertex J one zero one zero) one R := by
  have norm : Γ ⊢[PRAAx] normSq (axisDisplacement b H b j) ≐ height j (b*H)*height j (b*H) := by
    apply deriveNat; dsimp only [axisDisplacement, height]
    rw [normSq_code (Γ := Γ), zabs_sq (⟨j, b*H⟩ : ZT n)]; dsimp only [ZT.toZ]; ring
  refine distance_to_axis J b H b j R hb hR ?_
  unfold RetainedAxisGridDistance.withinAxis
  ipra_le! with [Common.mul_le_mul small small, congrMul (.eqRefl (R*R)) norm]

/-- **The floor at the margin point.** `|P(m)| ≥ 3/(E + 12q)`, with
`E = denominator q J (H+4) (rate q J)`, under the stage payment of the line one. -/
theorem margin_lower (q J L H z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*
      denominator q J (H+num 4) (rate q J)) (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (marginPoint J H z))
      (num 3) (denominator q J (H+num 4) (rate q J)+num 12*q) := by
  let R := rate q J; let T := H+num 4; let b := rawDen z; let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let Y := height tp tn; let v := row b T tp tn; let w := centeredVertex J b T b v
  let E := denominator q J T R; let D := width q J T R
  let C := CountedDiskPrincipalUniformPole.denominator q J; let pole := centeredVertex J one zero one zero
  have hb := raw_den_positive (Γ := Γ) z
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hC : Γ ⊢[PRAAx] le one C :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hR : Γ ⊢[PRAAx] le one R :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hE) (Common.one_le_succ _)
  have hF : Γ ⊢[PRAAx] le one (E+num 12*q) := le_trans hE (le_add_right _ _)
  have rowData := row_coordinates b T tp tn box
  have cw : Γ ⊢[PRAAx] canonical w := margin_canonical J H z
  show Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) w) (num 3) (E+num 12*q)
  refine (le_total (R*Y) b).orE ?_ ?_
  · exact lower_weaken _ (num 3) (E+num 12*q) two (num 8*q) hF.wk
      (positive_product _ _ (Common.one_le_succ (num 7)) hq).wk (by ipra_le!)
      (CountedDiskPrincipalUniformPole.stored_lower q J L w hq.wk hL.wk
        (margin_inner J H z hH box).wk cw.wk
        (distance_radius_mono w pole one R one C hR.wk hC.wk
          (by ipra_le! using [R, C, rate, CountedDiskPrincipalUniformPole.denominator])
          (axis_at_row J b T v R hb.wk hR.wk (le_congr (Γ := le (R*Y) b :: Γ)
            (congrMul (.eqRefl R) rowData.andE₂.andE₂.eqSymm.wk) (.eqRefl b) Prf.hyp0))))
  · exact lower_weaken _ (num 3) (E+num 12*q) (num 3) E hF.wk hE.wk (by ipra_le!)
      (stored_lower_extended q J L b T v R w hq.wk hL.wk hb.wk hR.wk rowData.andE₁.wk
        (box_height J H hH).wk (le_congr (Γ := le b (R*Y) :: Γ) (.eqRefl b)
          (congrMul (.eqRefl R) rowData.andE₂.andE₂.eqSymm.wk) Prf.hyp0)
        pay.wk cw.wk (distance_radius_mono w w zero D one D hD hD (by ipra_le!)
          (GaussianRationalPowerDifference.distance_refl_zero w D hD)).wk)

/-! ### The offset of the node -/

/-- `|z - m| ≤ |a - b|/b`. -/
theorem node_offset (J H z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4))) :
    Γ ⊢[PRAAx] distanceBounded z (marginPoint J H z)
      (height (realNumerator (anchor J) z) (rawDen z)) (rawDen z) :=
  horizontal_distance J (H+num 4) z hz box

/-- For `a ≤ b ≤ 2a`: `2|a - b| ≤ b`. -/
theorem half_height (a b : PTm n) (hhalf : Γ ⊢[PRAAx] le b (two*a)) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (height a b*two) (one*b) := by
  have e : Γ ⊢[PRAAx] height a b*two ≐ monus b a*two :=
    congrMul ((congrAdd (hab : Γ ⊢[PRAAx] monus a b ≐ zero)
      (.eqRefl (monus b a))).eqTrans (zero_add _)) (.eqRefl two)
  ipra_le! with [hhalf, eq_add_of_le hab, e]

/-- **The node is within `1/2` of its margin point** when `1/2 ≤ Re s ≤ 1`. -/
theorem node_half (J H z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16))
    (box : Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4)))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) z) (rawDen z)) :
    Γ ⊢[PRAAx] bounded (qsub z (marginPoint J H z)) one two :=
  distance_radius_mono z (marginPoint J H z) _ (rawDen z) one two (raw_den_positive z)
    Common.one_le_two (half_height _ _ hhalf hab) (node_offset J H z hz box)

/-- `m + (z - m) = z` for canonical `z`. -/
theorem node_readback (J H z : PTm n) (cz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qadd (marginPoint J H z) (qsub z (marginPoint J H z)) ≐ z :=
  GaussianRationalLinearProduct.add_sub_right _ z cz

#print axioms line_one_radius
#print axioms margin_cap
#print axioms margin_lower
#print axioms node_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueMargin
