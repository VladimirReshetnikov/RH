import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelTowerLarge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageClosenessPoint

/-!
# The change of level of a small value at an arbitrary canonical point with `Re s ≥ 1/2`

Notation of `RHLevelChangeSmall` and `RHLevelTowerChain`: `P_q = source q J (reportSplitStage q J L + 1)`
is the stored table of `G_q(s) = (s − 1)·L(s, χ₀ mod q)` at the stage
`k_q = prescribedStage q J L` (`= reportSplitStage q J L + 1`), `A = anchor J`, a chart point `z` is
the centred coordinate of `s = z + A`, and `towerLevel = 1·2·3·5·7·11·8 = 18480`.

The value steps `RHLevelChangeSmall.small_prime_step` and
`RHLevelChangeMultiple.value_multiple_step` are stated at a centred query
`centeredQuery J a b u v den` with three bounds on the point; only their wrappers
(`node_small_step`, `node_small_multiple`, `prime_step_uniform`, `multiple_step_uniform`,
`tower_small`) are stated at nodes `chartPoint (vertexCenter J S H j) w` of the report scan. This
module restates the wrappers at an ARBITRARY canonical chart point `z` with

    `|z| ≤ A − 1/4` (`hrad`),   `Re s ≥ 1/2` (`hhalf`: `rawDen z ≤ 2·realNumerator A z`),
    `|s| ≤ A` (`hs`: `bounded ((s − 1) + 1) A 1`),

the three hypotheses of `StageClosenessPoint.point_closeness`. The length term `L ≥ 8` is arbitrary;
the stages of all levels are the prescribed stages of the SAME `L`.

## Results

* `point_guards`: the coordinates read from the point (`centeredQuery J a E tp tn E ≐ z`) and the
  three bounds that the comparison with the corrected prefixes requires.
* `point_small_step`: `|P_q(z)| ≤ N/D` gives `|P_{qd}(z)| ≤ stepError/stepScale + 4N/D` for a prime
  `d ∤ q`.
* `point_small_multiple`: `|P_r(z)| ≤ N/D` gives `|P_{rm}(z)| ≤ multipleError/stepScale + N/D` for
  `m ∣ r^t`.
* `point_prime_uniform`, `point_multiple_uniform`: the same with uniform accuracies `C/W`
  (`cost q J + 1 ≤ C`, `W ≤ 2^(k_q)`).
* `point_tower_small`: `|P_1(z)| ≤ 3C/W` gives `|P_18480(z)| ≤ 4779·C/W`.
* `point_tower_small_budget`: the same with `C = costCap towerLevel J`, `W = 2^(k_1)`, the two
  rules discharged by `RHLevelTowerBudget.cost_cap` and `stage_mono`.

Not proved here: the three bounds on the point and its canonicity are hypotheses. Only an upper
bound passes along the chain. Nothing is derived for `Re s < 1/2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open CountedDiskPrincipalBoundaryCoordinates (read_from_radius imaginaryNegative imaginaryPositive
  realNumerator)
open CountedDiskPrincipalBoundaryPhase (phase_bound_from_coordinate)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate positive_product qadd)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReconstructionRoots (norm_from_distance)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open StageClosenessPoint (sixteenth_radius)
open RHLevelChangeSmall (small_prime_step stepError stepScale step_scale_positive)
open RHLevelChangeMultiple (value_multiple_step multipleError)
open RHLevelTowerBudget (costCap cost_cap stage_mono)
open RHLevelTowerChain (towerLevel level2 level6 level30 level210 level2310 level2_eq level6_eq
  level30_eq level210_eq eight_dvd not_dvd_level tower_positive prime_step_arith
  multiple_step_arith)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The coordinates read from a canonical point -/

section Point

variable (J z : PTm n)

/-- **The coordinates and the three bounds of a canonical point** with `|z| ≤ A − 1/4` and
`|s| ≤ A`: `1 ≤ rawDen z`, the centred query of the read coordinates is `z`, and the phase, the
coordinate and the query are bounded as `RHLevelChangeValue.value_prime_step` requires. -/
theorem point_guards (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one) :
    let E := rawDen z
    let a := realNumerator (anchor J) z
    let tp := imaginaryPositive z
    let tn := imaginaryNegative z
    Γ ⊢[PRAAx] le one E ⋏ ((centeredQuery J a E tp tn E ≐ z) ⋏
      (bounded (ComplexPhase.coefficient tp tn E) (anchor J) one ⋏
      (bounded (coordinate a E tp tn E) (anchor J) one ⋏
        bounded (centeredQuery J a E tp tn E)
          (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)))) := by
  intro E a tp tn
  have hA := anchor_positive (Γ := Γ) J
  have read := read_from_radius (anchor J) z hA hc (sixteenth_radius J z hrad)
  have query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  have hCoord : Γ ⊢[PRAAx] bounded (coordinate a E tp tn E) (anchor J) one :=
    bound_congr (chart_coordinate (anchor J) a E tp tn E z hA query.eqSymm) (.eqRefl _) (.eqRefl _)
      hs
  have hPhase := phase_bound_from_coordinate a E tp tn (anchor J) read.andE₁ hCoord
  have hz := bound_congr query.eqSymm (quarter_numerator J) (.eqRefl _) hrad
  exact .andI read.andE₁ (.andI query (.andI hPhase (.andI hCoord hz)))

/-- **A small value at a canonical point passes to the level `q·d`** (`d` prime, `d ∤ q`). -/
theorem point_small_step (q d L N D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L))) z) N D) :
    Γ ⊢[PRAAx] bounded (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L))) z)
      (stepError q d J L*D+(num 4*N)*stepScale q d J L) (stepScale q d J L*D) :=
  let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let g := point_guards J z hc hrad hs
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := g.andE₂.andE₁
  bound_congr (evaluate_congr (.eqRefl _) query) (.eqRefl _) (.eqRefl _)
    (small_prime_step q d J L a E tp tn E N D hq hd hnew hL g.andE₁ g.andE₁ hhalf
      g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂ hD
      (bound_congr (evaluate_congr (.eqRefl _) query.eqSymm) (.eqRefl _) (.eqRefl _) small))

/-- **A small value at a canonical point passes to the level `r·m`** when `m ∣ r^t`. -/
theorem point_small_multiple (r m t L N D : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (source r J (succ (reportSplitStage r J L))) z) N D) :
    Γ ⊢[PRAAx] bounded (evaluate (source (r*m) J (succ (reportSplitStage (r*m) J L))) z)
      (multipleError r m J L*D+N*stepScale r m J L) (stepScale r m J L*D) :=
  let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let g := point_guards J z hc hrad hs
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := g.andE₂.andE₁
  bound_congr (evaluate_congr (.eqRefl _) query) (.eqRefl _) (.eqRefl _)
    (norm_from_distance _ _ _ _ _ _ (step_scale_positive r m J L) hD
      (distance_congr (source_value (Γ := Γ) (r*m) J L (centeredQuery J a E tp tn E)).eqSymm
        (source_value (Γ := Γ) r J L (centeredQuery J a E tp tn E)).eqSymm (.eqRefl _) (.eqRefl _)
        (value_multiple_step r m t J L a E tp tn E hr hm hdiv hL g.andE₁ g.andE₁ hhalf
          g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂))
      (bound_congr (evaluate_congr (.eqRefl _) query.eqSymm) (.eqRefl _) (.eqRefl _) small))

/-! ### Uniform accuracies -/

/-- **One more prime, with uniform accuracy, at a canonical point**: `|P_q(z)| ≤ a·C/W` gives
`|P_{qd}(z)| ≤ (5 + 4a)·C/W`. -/
theorem point_prime_uniform (q d L a C W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hW : Γ ⊢[PRAAx] le one W)
    (hcq : Γ ⊢[PRAAx] le (succ (cost q J)) C) (hcq' : Γ ⊢[PRAAx] le (succ (cost (q*d) J)) C)
    (hU : Γ ⊢[PRAAx] le W (unit (prescribedStage q J L)))
    (hU' : Γ ⊢[PRAAx] le W (unit (prescribedStage (q*d) J L)))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L))) z) (a*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L))) z)
      ((num 5+num 4*a)*C) W :=
  bounded_radius_mono _ _ _ _ W (positive_product _ _ (step_scale_positive q d J L) hW) hW
    (prime_step_arith (cost q J) (cost (q*d) J) (unit (prescribedStage q J L))
      (unit (prescribedStage (q*d) J L)) W C a hcq (le_trans (le_succ_self _) hcq') hU hU')
    (point_small_step J z q d L (a*C) W hq hd hnew hL hc hrad hhalf hs hW small)

/-- **A multiple with the same primes, with uniform accuracy, at a canonical point**:
`|P_r(z)| ≤ a·C/W` gives `|P_{rm}(z)| ≤ (2 + a)·C/W` when `m ∣ r^t`. -/
theorem point_multiple_uniform (r m t L a C W : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hW : Γ ⊢[PRAAx] le one W)
    (hcr : Γ ⊢[PRAAx] le (succ (cost r J)) C) (hcr' : Γ ⊢[PRAAx] le (succ (cost (r*m) J)) C)
    (hU : Γ ⊢[PRAAx] le W (unit (prescribedStage r J L)))
    (hU' : Γ ⊢[PRAAx] le W (unit (prescribedStage (r*m) J L)))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source r J (succ (reportSplitStage r J L))) z) (a*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source (r*m) J (succ (reportSplitStage (r*m) J L))) z)
      ((two+a)*C) W :=
  bounded_radius_mono _ _ _ _ W (positive_product _ _ (step_scale_positive r m J L) hW) hW
    (multiple_step_arith (cost r J) (cost (r*m) J) (unit (prescribedStage r J L))
      (unit (prescribedStage (r*m) J L)) W C a hcr (le_trans (le_succ_self _) hcr') hU hU')
    (point_small_multiple J z r m t L (a*C) W hr hm hdiv hL hc hrad hhalf hs hW small)

/-! ### The level 18480 -/

/-- **The small value at the level 18480, at a canonical point.** `|P_1(z)| ≤ 3C/W` at a canonical
point with `|z| ≤ A − 1/4`, `Re s ≥ 1/2`, `|s| ≤ A` gives `|P_18480(z)| ≤ 4779·C/W` at the same
point, when `cost q J + 1 ≤ C` and `W ≤ 2^(k_q)` at the levels of the chain. -/
theorem point_tower_small (L C W : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (hW : Γ ⊢[PRAAx] le one W)
    (hcost : ∀ q : PTm n, (Γ ⊢[PRAAx] le q towerLevel) → (Γ ⊢[PRAAx] le (succ (cost q J)) C))
    (hU : ∀ q : PTm n, (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] le W (unit (prescribedStage q J L))))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source one J (succ (reportSplitStage one J L))) z)
      (num 3*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L))) z)
      (num 4779*C) W :=
  let step (q d a : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hqd : Γ ⊢[PRAAx] le one (q*d))
      (lq : Γ ⊢[PRAAx] le q towerLevel) (lqd : Γ ⊢[PRAAx] le (q*d) towerLevel)
      (pd : Γ ⊢[PRAAx] prime d) (nd : Γ ⊢[PRAAx] neg (dvd d q))
      (s : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L))) z) (a*C) W) :=
    point_prime_uniform J z q d L a C W hq pd nd hL hc hrad hhalf hs hW
      (hcost q lq) (hcost (q*d) lqd) (hU q hq) (hU (q*d) hqd) s
  let s1 := step one two (num 3) (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 2 1 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 1 2 one (by norm_num) (by decide) (.eqRefl _)) small
  let s2 := step level2 (num 3) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 3 1 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 2 3 _ (by norm_num) (by decide) level2_eq) s1
  let s3 := step level6 (num 5) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 5 2 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 6 5 _ (by norm_num) (by decide) level6_eq) s2
  let s4 := step level30 (num 7) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 7 2 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 30 7 _ (by norm_num) (by decide) level30_eq) s3
  let s5 := step level210 (num 11) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 11 3 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 210 11 _ (by norm_num) (by decide) level210_eq) s4
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (point_multiple_uniform J z level2310 (num 8) (num 3) L _ C W (by ipra_pos) (by ipra_pos)
      eight_dvd hL hc hrad hhalf hs hW (hcost level2310 (by ipra_le!))
      (hcost towerLevel (le_refl _)) (hU level2310 (by ipra_pos)) (hU towerLevel tower_positive) s5)

/-- **The small value at the level 18480 against the stage of the modulus one.**
`|P_1(z)| ≤ 3·costCap/2^(k_1)` gives `|P_18480(z)| ≤ 4779·costCap/2^(k_1)`, with
`costCap = costCap towerLevel J` and `k_1 = prescribedStage 1 J L`, for every length term
`L ≥ 8`. -/
theorem point_tower_small_budget (L : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hc : Γ ⊢[PRAAx] canonical z)
    (hrad : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) z) qone) (anchor J) one)
    (small : Γ ⊢[PRAAx] bounded (evaluate (source one J (succ (reportSplitStage one J L))) z)
      (num 3*costCap towerLevel J) (unit (prescribedStage one J L))) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L))) z)
      (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) :=
  point_tower_small J z L (costCap towerLevel J) (unit (prescribedStage one J L)) hL hc hrad hhalf
    hs (unit_positive _) (fun q hq => cost_cap towerLevel J q tower_positive hq)
    (fun q hq => stage_mono q J L hq) small

end Point

#print axioms point_guards
#print axioms point_small_step
#print axioms point_small_multiple
#print axioms point_prime_uniform
#print axioms point_multiple_uniform
#print axioms point_tower_small
#print axioms point_tower_small_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsLevel
