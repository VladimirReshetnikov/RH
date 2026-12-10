import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageCloseness
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase

/-!
# Closeness of the stored principal tables of two stages at a canonical point of the chart

Notation. `q J z k k′` are arbitrary terms, `A = anchor J = 1024·(J+12)²`,
`T_k = PrincipalTaylorSplit.source q J k` is the stored principal table of the level `q` at the
stage `k`, `E = StageClosenessLater.stageCost q J`. A point `z` of the chart is the centred
coordinate of `s = z + A`; `regularizingFactor A z = (A − 1) + z` is `s − 1`, and
`realNumerator A z / rawDen z = Re s` (`CountedDiskPrincipalBoundaryCoordinates`).

`StageCloseness.stage_closeness` is stated at a centred query
`centeredQuery J a b u v den`. Here the point is an arbitrary canonical Gaussian rational: its
coordinates are read from the point (`read_from_radius`).

## Results

For `q ≥ 1` and a canonical `z` with

    `|z| ≤ A − 1/4` (`hrad`),   `Re s ≥ 1/2` (`hhalf`: `rawDen z ≤ 2·realNumerator A z`),
    `|s| ≤ A` (`hs`: `bounded ((s − 1) + 1) A 1`):

* `sixteenth_radius`: `|z| ≤ A − 1/4` gives `|z| ≤ A − 1/16`.
* `point_closeness`: `|T_k(z) − T_{k′}(z)| ≤ E/2^k + E/2^(k′)` for all `k`, `k′`.
* `point_closeness_le`: `|T_k(z) − T_{k′}(z)| ≤ 2E/2^k` for `k ≤ k′`.
* `point_closeness_succ`: `|T_{k′+1}(z) − T_{k+1}(z)| ≤ 2E/2^(k+1)` for `k ≤ k′`, the later stage
  first (the order of the hypothesis `close` of `CutTransferPoint.principal_transfer_at_root`
  and of `FloorFromMarginNode.node_margin_absurd_close`).

Not proved here: the three bounds on the point and its canonicity (hypotheses); closeness for
`Re s < 1/2` or `|s| > A`; closeness at two different points.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessPoint

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (read_from_radius imaginaryNegative imaginaryPositive
  realNumerator)
open CountedDiskPrincipalBoundaryPhase (phase_bound_from_coordinate)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical evaluate qadd)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open StageClosenessLater (stageCost)
open StageCloseness (stage_closeness stage_closeness_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|z| ≤ A − 1/4` gives `|z| ≤ A − 1/16`. -/
theorem sixteenth_radius (J z : PTm n)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4)) :
    Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16) := by
  have hA := anchor_positive (Γ := Γ) J
  have h4 : Γ ⊢[PRAAx] le one (num 4*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hA
  have h16 : Γ ⊢[PRAAx] le one (num 16*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hA
  have e4 := natEq (eq_add_of_le h4)
  have e16 := natEq (eq_add_of_le h16)
  have fit : Γ ⊢[PRAAx] le (monus (num 4*anchor J) one*num 16)
      (monus (num 16*anchor J) one*num 4) := by
    ipra_le 12 using
      linear_combination (-4)*e16+16*e4
  exact bounded_radius_mono z _ _ _ _ (Common.one_le_succ (num 3)) (Common.one_le_succ (num 15))
    fit hrad

section Point

variable (q J z : PTm n)

/-- **Two arbitrary stages at a canonical point with `|z| ≤ A − 1/4`, `Re s ≥ 1/2`, `|s| ≤ A`.** -/
theorem point_closeness (k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J k') z)
      (stageCost q J*unit k'+stageCost q J*unit k) (unit k*unit k') := by
  let A := anchor J
  let E := rawDen z
  let a := realNumerator A z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  have hA := anchor_positive (Γ := Γ) J
  have read := read_from_radius A z hA hc (sixteenth_radius J z hrad)
  have query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  have hCoord : Γ ⊢[PRAAx] bounded (coordinate a E tp tn E) A one :=
    bound_congr (chart_coordinate A a E tp tn E z hA query.eqSymm) (.eqRefl _) (.eqRefl _) hs
  have hPhase := phase_bound_from_coordinate a E tp tn A read.andE₁ hCoord
  have hz := bound_congr query.eqSymm (quarter_numerator J) (.eqRefl _) hrad
  exact distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf hPhase hCoord hz)

/-- **Two ordered stages at such a point**: the accuracy of the coarser stage. -/
theorem point_closeness_le (k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J k') z)
      (two*stageCost q J) (unit k) := by
  let A := anchor J
  let E := rawDen z
  let a := realNumerator A z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  have hA := anchor_positive (Γ := Γ) J
  have read := read_from_radius A z hA hc (sixteenth_radius J z hrad)
  have query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  have hCoord : Γ ⊢[PRAAx] bounded (coordinate a E tp tn E) A one :=
    bound_congr (chart_coordinate A a E tp tn E z hA query.eqSymm) (.eqRefl _) (.eqRefl _) hs
  have hPhase := phase_bound_from_coordinate a E tp tn A read.andE₁ hCoord
  have hz := bound_congr query.eqSymm (quarter_numerator J) (.eqRefl _) hrad
  exact distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness_le q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf hPhase hCoord hz hk)

/-- **The later stage first, at successor stages**: for `k ≤ k′`,
`|T_{k′+1}(z) − T_{k+1}(z)| ≤ 2E/2^(k+1)`. -/
theorem point_closeness_succ (k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J (succ k')) z)
      (evaluate (source q J (succ k)) z) (two*stageCost q J) (unit (succ k)) :=
  distance_symmetric _ _ _ _ (unit_positive _)
    (point_closeness_le q J z (succ k) (succ k') hq hc hrad hhalf hs (Order.succ_le_succ hk))

end Point

#print axioms sixteenth_radius
#print axioms point_closeness
#print axioms point_closeness_le
#print axioms point_closeness_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessPoint
