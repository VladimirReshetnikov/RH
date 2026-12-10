import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorLine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRegion

/-!
# No root of the principal split with `Re ρ ≥ 1 − 1/W`, at every sufficiently high stage

Notation. `q ≥ 1`, `L ≥ 8`, `J` arbitrary terms, `k = reportSplitStage q J L`,
`k_1 = prescribedStage q J L = k + 1`, `T = source q J (k+1)` the stored principal table,
`R = PrincipalTaylorSplit.roots q J k` the root list of its split. For a box height `H`:

    `W = RightHalfFloorLine.stripWidth q J H`       (the inverse half-width of the strip about 1),
    `floorBound q J H = RightHalfFloorRight.floorDenominator W + lineDenominator q J H`.

Both are terms in `q`, `J`, `H` only (no `L`). The two regions of `RightHalfFloorRight` (`Re s ≥ 1 +
1/R₀`, ANY rate `R₀`) and `RightHalfFloorLine` (`|Re s − 1| ≤ 1/W`) are joined at `R₀ = W`: there
is no gap between them.

For an entry `ρ` of the root list: `D = rawDen ρ`, `P = realPositive J ρ`, `N = realNegative ρ`,
`P′ = imagPositive ρ`, `N′ = imagNegative ρ` (`Re s = (P − N)/D`, `Im s = (P′ − N′)/D`).

## Results

* `half_of_near`: `W·b ≤ W·a + b` and `2 ≤ W` give `b ≤ 2a`.
* `strip_width_two`: `2 ≤ stripWidth q J H` for `q ≥ 1`.
* `vertex_floor` (**the floor on `1 − 1/W ≤ Re s ≤ 4`**): at a vertex `centeredVertex J S H i j`
  with `W·S ≤ W·i + S`, `i ≤ 4S`, `j ≤ 2·S·H`, `H ≤ J + 12`:

      `|T(z)| ≥ 1/floorBound q J H`

  under the single stage condition `cost q J · floorBound q J H ≤ 2^(k_1)`.
* `point_floor`: the same at a canonical point `ρ` with `W·(D + N) ≤ W·P + D`, `P ≤ 4D + N`,
  `|Im| ≤ J + 8` (`H = J + 8`), together with `|ρ| ≤ anchor J`.
* `right_half_root_absurd` (**no root right of `1 − 1/W`**): a listed root of the split of the
  stage `k` with these four inequalities derives every formula, under
  `cost q J · floorBound q J (J+8) ≤ 2^(k_1)`.
* `right_half_root_absurd_length`: at `q = 1` the stage condition follows from
  `cost 1 J · floorBound 1 J (J+8) ≤ 2·L` (`HighStageRootsSmall.stage_exceeds_length`): a lower
  bound on the free length term, with a stage-free left side.

The stage occurs only in the payment, as a lower bound.

Not proved here: nothing is assumed beyond the displayed hypotheses. Nothing is proved for
`Re ρ < 1 − 1/W`. The stage has the report form `reportSplitStage q J L`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorRoot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalOrdinateBand (rate)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalPoleOrdinateFloor (height)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (valueCap)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedRightCrossingSeparation (rightVertexRow)
open HighStageRootsMargin (direct_root_absurd)
open HighStageRootsRegion (vertex_coordinates point_bounds)
open HighStageRootsSmall (stage_readback stage_exceeds_length)
open RightHalfFloorLine (lineDenominator stripWidth line_denominator_positive
  strip_width_positive strip_lower)
open RightHalfFloorRight (floorDenominator floor_denominator_positive vertex_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the floor on `Re s ≥ 1 − 1/stripWidth`. -/
def floorBound (q J H : PTm n) : PTm n :=
  floorDenominator (stripWidth q J H)+lineDenominator q J H

theorem floor_bound_positive (q J H : PTm n) : Γ ⊢[PRAAx] le one (floorBound q J H) :=
  le_trans (line_denominator_positive q J H) (le_add_left _ _)

/-- `W·b ≤ W·a + b` and `2 ≤ W` give `b ≤ 2a`. -/
theorem half_of_near (W a b : PTm n) (hW : Γ ⊢[PRAAx] le two W)
    (h : Γ ⊢[PRAAx] le (W*b) (W*a+b)) : Γ ⊢[PRAAx] le b (two*a) := by
  have eW : Γ ⊢[PRAAx] W ≐ two+monus W two := eq_add_of_le hW
  exact Common.mul_cancel_le (Common.one_le_succ _) (by
    ipra_le! with [h, congrMul eW (.eqRefl b), congrMul eW (.eqRefl a), zero_le (monus W two*a)] :
    Γ ⊢[PRAAx] le (succ (monus W two)*b) (succ (monus W two)*(two*a)))

/-- `2 ≤ stripWidth q J H`. -/
theorem strip_width_two (q J H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le two (stripWidth q J H) :=
  le_trans (le_trans (by ipra_le! with [hq] : Γ ⊢[PRAAx] le two (num 12*q)) (le_add_left _ _))
    (le_congr (Common.mul_one_right (lineDenominator q J H)) (.eqRefl _)
      (mul_le_mul_left (lineDenominator q J H) (Common.one_le_succ (valueCap q J))))

/-- **The floor of the stored principal table on `1 − 1/W ≤ Re s ≤ 4`**, at a vertex. -/
theorem vertex_floor (q J L S H i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hleft : Γ ⊢[PRAAx] le (stripWidth q J H*S) (stripWidth q J H*i+S))
    (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorBound q J H)
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L)))
      (centeredVertex J S H i j)) one (floorBound q J H) := by
  let W := stripWidth q J H; let FD := floorDenominator W; let M := lineDenominator q J H
  let B := floorBound q J H; let E := denominator q J H (rate q J)
  let c := PrincipalPrescribedCofinalComparison.cost q J
  have hW : Γ ⊢[PRAAx] le one W := strip_width_positive q J H
  have hFD : Γ ⊢[PRAAx] le one FD := floor_denominator_positive W hW
  have hM : Γ ⊢[PRAAx] le one M := line_denominator_positive q J H
  have hB : Γ ⊢[PRAAx] le one B := floor_bound_positive q J H
  have hl := half_of_near W i S (strip_width_two q J H hq) hleft
  refine (le_total (succ W*S) (W*i)).orE ?_ ?_
  · exact lower_weaken _ one B one FD hB.wk hFD.wk (mul_le_mul_left one (le_add_right FD M)).wk
      (vertex_lower q J L S H i j W hq.wk hL.wk hS.wk hW.wk
        (.andI (Common.mul_cancel_le hW.wk (by ipra_le! with [(Prf.hyp0 : _ ⊢[PRAAx] le (succ W*S) (W*i))])) Prf.hyp0)
        hr.wk hj.wk hH.wk (le_trans (mul_le_mul_left c (le_add_right FD M)) pay).wk)
  · have near : le (W*i) (succ W*S) :: Γ ⊢[PRAAx] le (W*height i S) S := (le_total i S).orE
      (le_congr (congrMul (.eqRefl W) ((congrAdd (Prf.hyp0 : _ ⊢[PRAAx] monus i S ≐ zero)
        (.eqRefl (monus S i))).eqTrans (zero_add _)).eqSymm) (.eqRefl S)
        (by ipra_le! with [hleft.wk.wk, congrMul (.eqRefl W) (eq_add_of_le (Prf.hyp0 : _ ⊢[PRAAx] le i S))]))
      (le_congr (congrMul (.eqRefl W) ((congrAdd (.eqRefl (monus i S))
        (Prf.hyp0 : _ ⊢[PRAAx] monus S i ≐ zero)).eqTrans (add_zero _)).eqSymm) (.eqRefl S)
        (by ipra_le! with [(Prf.hyp0.wk : _ ⊢[PRAAx] le (W*i) (succ W*S)),
          congrMul (.eqRefl W) (eq_add_of_le (Prf.hyp0 : _ ⊢[PRAAx] le S i))]))
    exact lower_weaken _ one B two M hB.wk hM.wk
      (le_congr (one_mul M).eqSymm (.eqRefl _) (le_trans (le_add_left M FD)
        (le_of_eq_add (d := FD+M) (by dsimp only [B, floorBound]; ipra_ring))))
      (strip_lower q J L S H i j hq.wk hL.wk hS.wk hl.wk hr.wk hj.wk hH.wk near
        (le_trans (mul_le_mul_left c (le_trans (le_add_right E (num 12*q)) (le_add_left M FD))) pay).wk)

section Point

variable (q J L ρ : PTm n)

/-- **The floor at a canonical point with `1 − 1/W ≤ Re s ≤ 4`, `|Im s| ≤ J + 8`**
(`W = stripWidth q J (J+8)`), and `|ρ| ≤ anchor J`. -/
theorem point_floor (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hc : Γ ⊢[PRAAx] canonical ρ)
    (left : Γ ⊢[PRAAx] le (stripWidth q J (J+num 8)*(rawDen ρ+realNegative ρ))
      (stripWidth q J (J+num 8)*realPositive J ρ+rawDen ρ))
    (right : Γ ⊢[PRAAx] le (realPositive J ρ) (num 4*rawDen ρ+realNegative ρ))
    (down : Γ ⊢[PRAAx] le (imagNegative ρ) (rawDen ρ*(J+num 8)+imagPositive ρ))
    (up : Γ ⊢[PRAAx] le (imagPositive ρ) (rawDen ρ*(J+num 8)+imagNegative ρ))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorBound q J (J+num 8))
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) ρ) one
        (floorBound q J (J+num 8)) ⋏ bounded ρ (anchor J) one := by
  let W := stripWidth q J (J+num 8); let D := rawDen ρ
  let P := realPositive J ρ; let N := realNegative ρ; let x := rootAbscissa J ρ
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive ρ
  have wide : Γ ⊢[PRAAx] le D (W*D) :=
    le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D (strip_width_positive q J (J+num 8)))
  have ex : Γ ⊢[PRAAx] P ≐ N+x := eq_add_of_le (Common.mul_cancel_le (strip_width_positive q J (J+num 8)) (by ipra_le! with [left, wide]))
  have hleft : Γ ⊢[PRAAx] le (W*D) (W*x+D) := by ipra_le! with [left, congrMul (.eqRefl W) ex]
  have half : Γ ⊢[PRAAx] le (D+two*N) (two*P) := by
    ipra_le! with [half_of_near W x D (strip_width_two q J (J+num 8) hq) hleft, ex]
  have vc := vertex_coordinates J ρ hc half right down up
  exact .andI
    (lower_congr (evaluate_congr (.eqRefl _) vc.andE₁) (.eqRefl _) (.eqRefl _)
      (vertex_floor q J L D (J+num 8) x (rightVertexRow (J+num 8) ρ) hq hL hD hleft
        vc.andE₂.andE₂.andE₁ vc.andE₂.andE₂.andE₂ (by ipra_le!) pay))
    (PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J ρ
      (bound_congr (.eqRefl ρ) (PrincipalTaylorActiveAgreement.quarter_numerator J) (.eqRefl _)
        (point_bounds J ρ hc half right down up).andE₁))

end Point

/-- **No root of the principal split with `1 − 1/W ≤ Re ρ ≤ 4`, `|Im ρ| ≤ J + 8`**, at the stage
`reportSplitStage q J L` of every length term `L ≥ 8` with
`cost q J · floorBound q J (J+8) ≤ 2^(prescribedStage q J L)`. -/
theorem right_half_root_absurd (q J L i : PTm n) (φ : Fm PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots q J (reportSplitStage q J L))))
    (left : Γ ⊢[PRAAx] le
      (stripWidth q J (J+num 8)*
        (rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)+
          realNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
      (stripWidth q J (J+num 8)*
        realPositive J (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)+
        rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (right : Γ ⊢[PRAAx] le
      (realPositive J (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (num 4*rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)+
        realNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (down : Γ ⊢[PRAAx] le
      (imagNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)*(J+num 8)+
        imagPositive (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (up : Γ ⊢[PRAAx] le
      (imagPositive (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)*(J+num 8)+
        imagNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorBound q J (J+num 8))
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] φ := by
  let k := reportSplitStage q J L; let B := floorBound q J (J+num 8)
  have pf := point_floor q J L _ hq hL
    (canonical_coefficient_at (principalRoots q J L) i (principal_roots_canonical q J L hq hL) hi)
    left right down up pay
  have hB : Γ ⊢[PRAAx] le one B := floor_bound_positive q J (J+num 8)
  have twice : Γ ⊢[PRAAx] le (two*B) (unit (prescribedStage q J L)) :=
    le_trans (mul_le_mul_right B (le_trans (by ipra_le! : Γ ⊢[PRAAx] le two (num 7))
      (le_trans (le_add_left _ _) (le_add_left _ _)))) pay
  have grow : Γ ⊢[PRAAx] le (unit (prescribedStage q J L)) (unit (two*succ k)) :=
    unit_monotone (le_congr (stage_readback q J L) (.eqRefl _) (by ipra_le! : Γ ⊢[PRAAx] le (succ k) (two*succ k)))
  exact direct_root_absurd q J L i one B φ hq hL hB hi pf.andE₂ pf.andE₁ (by ipra_le! with [hB, twice, grow])

/-- **The same at the modulus one, with the stage condition as a lower bound on the length term**:
`cost 1 J · floorBound 1 J (J+8) ≤ 2·L`. -/
theorem right_half_root_absurd_length (J L i : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i
      (length (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))))
    (left : Γ ⊢[PRAAx] le
      (stripWidth one J (J+num 8)*
        (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)+
          realNegative (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
      (stripWidth one J (J+num 8)*
        realPositive J (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)+
        rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (right : Γ ⊢[PRAAx] le
      (realPositive J (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (num 4*rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)+
        realNegative (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (down : Γ ⊢[PRAAx] le
      (imagNegative (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)*(J+num 8)+
        imagPositive (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (up : Γ ⊢[PRAAx] le
      (imagPositive (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)*(J+num 8)+
        imagNegative (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one J*floorBound one J (J+num 8)) (two*L)) :
    Γ ⊢[PRAAx] φ :=
  right_half_root_absurd one J L i φ (le_refl one) hL hi left right down up
    (le_trans pay (stage_exceeds_length J L))

#print axioms vertex_floor
#print axioms point_floor
#print axioms right_half_root_absurd
#print axioms right_half_root_absurd_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorRoot
