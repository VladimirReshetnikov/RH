import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformSplitTransfer
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialReference

/-!
# The principal link of the far-right identity, from the table of `(s − 1)·L(s, χ₀)` to its roots

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 52–58 (`logDerivMean`: `entireL χ` is `L(s, χ)`, times
`s − 1` for the principal `χ`, so `−L'/L(s, χ₀) = 1/(s − 1) − E'/E(s)` for `E = entireL χ₀`) and
lines 338–348 (only `ψ = 1` contributes the term `1/(s − 1)`).

## The objects

* `PrincipalTaylorSplit.source q J k` is the scheduled Taylor table, at the stage `k`, of the
  pole-corrected principal function `G(s) = (s − 1)·L(s, χ₀)` of the level `q`, in the centred
  coordinate `z = s − anchor J` (the finite counterpart of `entireL 1`).
* `PrimeWindowTowerPrincipalColumn.principalModel q J k z = 1/(z − c) − G_k'(z)/G_k(z)`, with
  `c = centeredVertex J 1 0 1 0` the coordinate of `s = 1`.
* `PrincipalTaylorSplit.roots q J t` is the root list returned by the split of the table of the
  stage `t + 1`; `CountedDiskPrincipalSplitChart.reportSplitStage q J L` is the stage prescribed
  for a report of length `L ≥ 8`.
* `MellinTwistPrincipal.principalName q a b j H s₀` is the Cauchy name at precision `s₀` of the
  Dirichlet series `Σ_{gcd(t,q)=1} Λ(t)·t^{-s} = −L'/L(s, χ₀)` at `s = a/b + i(j − bH)/b`
  (`PrincipalRightVaryingMomentName.nameF`).

## What is proved

At a vertex `z = centeredVertex J b H a j` with `2b ≤ a ≤ 4b`, `j ≤ 2bH`, `H ≤ J + 8`, and
`t = reportSplitStage q J L`, `L ≥ 8`, `R = roots q J t`, `s = chartPoint (chartOrigin J) z`:

* `model_against_roots`:

      `|principalModel q J (t+1) z − (1/(s − 1) − Σ_{r ∈ R} 1/(z − r))| ≤ splitTransferCost q J / 2^(t+1)`,

  from `PrincipalRightUniformSplitTransfer.right_strip_split_transfer` (the returned split against
  the source table), `PrincipalRightContourRootSum.principal_row_at_right` (the returned split is
  exactly the root sum) and the chart facts of `FarRightPrincipalChart` (`s − 1 = z − pole J`,
  `pole J = c`).
* `principal_link`: for any Gaussian rational `P` (the principal name) and any level
  `m ≤ t + 1`, from the single hypothesis

      `nameTable : |P − principalModel q J (t+1) z| ≤ εn/2^m`

  the principal link of `FarRightPoint.far_right_point`:
  `|P − (1/(s − 1) − Σ_{r ∈ R} 1/(z − r))| ≤ (εn + splitTransferCost q J)/2^m`.

Not proved here: `nameTable`, the comparison of the Dirichlet name of `−L'/L(s, χ₀)` with the Taylor
model `1/(s − 1) − G'/G` at a vertex of the strip `2 ≤ Re s ≤ 3`. It is the strip counterpart of
`PrimeWindowTowerPrincipalColumn.principal_column_at_vertex` (Euler prefix against
`principalModel q J (reportStage q J u) z`, proved there only for `H ≤ 8` and in the disk
`withinAxis b H a j N`, `collarScale q J ≤ N`, about `1`) composed with
`PrincipalRightVaryingMomentName.prefix_against_name` (Euler prefix against the name);
`FarRightPrincipalName.name_table_strip` derives it from inequalities between explicit parameter
terms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalLink

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNamedDifference (negative_distance)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  reversed_difference)
open GaussianRationalMetric (distanceBounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qsub_congr)
open PrincipalPoleContourGuards (pole)
open PrincipalRightContourRootSum (principalRow principal_row_at_right)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightUniformSplitTransfer (splitTransferCost right_strip_split_transfer)
open PrincipalTaylorSplit (roots)
open PrimeWindowTowerPrincipalColumn (principalModel)
open QuadraticRightBoxGrid (centeredVertex)
open WeightedContourTables (chartPoint)
open WeightedContourRH (chartOrigin)
open FarRightPrincipalChart (pole_vertex chart_shift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The Taylor model of the principal character against the roots of its split**, at a vertex of
the strip `2 ≤ Re s ≤ 4`. -/
theorem model_against_roots (q J L b H a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (hright : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] distanceBounded
      (principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b H a j))
      (qsub (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone))
        (rootSum (roots q J (reportSplitStage q J L))
          (length (roots q J (reportSplitStage q J L))) (centeredVertex J b H a j)))
      (splitTransferCost q J) (unit (succ (reportSplitStage q J L))) := by
  have hU : Γ ⊢[PRAAx] le one (unit (succ (reportSplitStage q J L))) := unit_positive _
  have transfer : Γ ⊢[PRAAx] distanceBounded (principalRow q J L (centeredVertex J b H a j))
      (scheduledPrincipalRow q J L (centeredVertex J b H a j)) (splitTransferCost q J)
      (unit (succ (reportSplitStage q J L))) :=
    right_strip_split_transfer q J L b H a j hq hL hb hleft hright hj hH
  have row : Γ ⊢[PRAAx] principalRow q J L (centeredVertex J b H a j) ≐
      qsub (rootSum (roots q J (reportSplitStage q J L))
          (length (roots q J (reportSplitStage q J L))) (centeredVertex J b H a j))
        (reciprocal (qsub (centeredVertex J b H a j) (pole J))) :=
    principal_row_at_right q J L b H a j hq hL hb hleft hright hj hH
  have eModel : Γ ⊢[PRAAx] qnegative (scheduledPrincipalRow q J L (centeredVertex J b H a j)) ≐
      principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b H a j) :=
    (show Γ ⊢[PRAAx] qnegative (scheduledPrincipalRow q J L (centeredVertex J b H a j)) ≐
        qsub (reciprocal (qsub (centeredVertex J b H a j) (pole J)))
          (GaussianTaylorSplitLogDerivative.logDerivative
            (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L)))
            (centeredVertex J b H a j)) from reversed_difference _ _).eqTrans
      (show Γ ⊢[PRAAx] qsub (reciprocal (qsub (centeredVertex J b H a j) (pole J)))
          (GaussianTaylorSplitLogDerivative.logDerivative
            (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L)))
            (centeredVertex J b H a j)) ≐
          principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b H a j) from
        qsub_congr (reciprocal_congr (qsub_congr (.eqRefl _) (pole_vertex J).eqSymm)) (.eqRefl _))
  have eRoots : Γ ⊢[PRAAx] qnegative (principalRow q J L (centeredVertex J b H a j)) ≐
      qsub (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone))
        (rootSum (roots q J (reportSplitStage q J L))
          (length (roots q J (reportSplitStage q J L))) (centeredVertex J b H a j)) :=
    (negative_congr row).eqTrans ((reversed_difference _ _).eqTrans
      (qsub_congr (reciprocal_congr (chart_shift J (centeredVertex J b H a j)).eqSymm)
        (.eqRefl _)))
  exact distance_congr eModel eRoots (.eqRefl _) (.eqRefl _)
    (negative_distance _ _ _ _ hU (distance_symmetric _ _ _ _ hU transfer))

/-- **The principal link from the name–table comparison.** -/
theorem principal_link (q J L b H a j m P εn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (hright : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hm : Γ ⊢[PRAAx] le m (succ (reportSplitStage q J L)))
    (nameTable : Γ ⊢[PRAAx] distanceBounded P
      (principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b H a j)) εn (unit m)) :
    Γ ⊢[PRAAx] distanceBounded P
      (qsub (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone))
        (rootSum (roots q J (reportSplitStage q J L))
          (length (roots q J (reportSplitStage q J L))) (centeredVertex J b H a j)))
      (εn+splitTransferCost q J) (unit m) :=
  distance_triangle_same _ _ _ _ _ _ (unit_positive m) nameTable
    (dyadic_weaken _ _ _ m _ hm (model_against_roots q J L b H a j hq hL hb hleft hright hj hH))

#print axioms model_against_roots
#print axioms principal_link

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalLink
