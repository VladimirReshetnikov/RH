import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalLink
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalStage

/-!
# The far-right identity at a vertex, with the chart, the stage and the principal roots closed

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 52–58 and 322–351; `Lib/Analytic/Landau.lean`, lines
229–230 (see `FarRightPoint`, module doc).

## What is proved

`FarRightPoint.far_right_point_concrete` at the chart origin `r0 = WeightedContourRH.chartOrigin J`
and with the principal root list

    `principalRoots q J u = roots q J (reportSplitStage q J (reportLength u))`,

the roots of the split of the principal table `source q J (reportStage q J u)` (the table of
`(s − 1)·L(s, χ₀)` at the report stage of a level `u ≥ m`; `u` is free, so that the stage of the
principal table can be taken as late as the comparison with the Dirichlet name requires).
Discharged here:

* `hm` (`FarRightPrincipalStage.level_le_stage`);
* the chart identities `hs`, `h1`, `hI` (`FarRightPrincipalChart.chart_point_inverse`,
  `chart_shift_inverse`, `chart_atom_factor`);
* the half "principal table ↔ root sum" of the principal link
  (`FarRightPrincipalLink.principal_link`, with `m ≤ u ≤ reportStage q J u` from
  `PrimeRemainderPrincipalLogDerivative.report_stage_late`).

`far_right_point_closed`: at `s = a/b + i(j − bH)/b`, `2b ≤ a ≤ 3b`, `z = centeredVertex J b H a j`,

    `|chartModel K rb κ (count q + 1) r0 (untwistedRoots ++ principalRoots q J u) twistedRoots z
        − windowSide K (rb − r0) κ (count q + 1) s Q_d|
      ≤ (1 + b⁴·(count q·εu + (εn + splitTransferCost q J) + (count q + 1)·εt))/2^m`,

`εu = 8 + 128·derivativeCap q J`, `εt = 8 + 128·derivativeCap (q·d) J`, the splits of the
nonprincipal tables at the stage `tableStage r q d J b`, `r = decayPrecision q d a b j H m`.

Not proved here (named hypotheses of `far_right_point_closed`):

* the point, level and twist conditions `hq hd ho hc hb hleft h3 hj hH`, and `hu : m ≤ u`;
* `nameTable`: `|principalName q a b j H (binaryLength b⁴ + m + 1)
    − principalModel q J (reportStage q J u) z| ≤ εn/2^m`, the comparison of the Dirichlet name of
  `−L'/L(s, χ₀)` with `1/(s − 1) − G'/G(s)` for the Taylor table `G` of `(s − 1)·L(s, χ₀)` at the
  stage `reportStage q J u`, at a vertex of the strip `2 ≤ Re s ≤ 3`, `|Im s| ≤ H ≤ J + 8`. It is
  the strip counterpart of `PrimeWindowTowerPrincipalColumn.principal_column_at_vertex` (which
  needs `H ≤ 8` and a vertex in the disk of radius `1/collarScale q J` about `1`) composed with
  `PrincipalRightVaryingMomentName.prefix_against_name`. `FarRightPrincipalName.name_table_strip`
  derives it from inequalities between explicit parameter terms.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalClosed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open MellinTwistPrincipal (principalName)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large
  report_stage_late)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalTaylorSplit (roots)
open PrimeWindowTowerPrincipalColumn (principalModel)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open DecayGridConcrete (decayPrecision)
open WeightedContourTables (chartPoint chartPole)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open FarRightValue (windowSide)
open FarRightSums (untwistedRoots twistedRoots)
open FarRightLinks (mellinQuadrature tableStage)
open FarRightPoint (far_right_point_concrete)
open FarRightPrincipalChart (chart_point_inverse chart_shift_inverse chart_atom_factor)
open FarRightPrincipalLink (principal_link)
open FarRightPrincipalStage (level_le_stage)

/-- The root list of the split of the principal table at the report stage of the level `u`. -/
def principalRoots {n : ℕ} (q J u : PTm n) : PTm n :=
  roots q J (reportSplitStage q J (reportLength u))

variable {Γ : List (Fm PTm 1)}

/-- **The far-right identity at a vertex of the strip `2 ≤ Re s ≤ 3`, with the chart, the stage and
the principal roots closed.** The only analytic hypothesis left is `nameTable`. -/
theorem far_right_point_closed (q d J a b H j m u K rb κ εn : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hu : Γ ⊢[PRAAx] le m u)
    (nameTable : Γ ⊢[PRAAx] distanceBounded
      (principalName q a b j H (binaryLength (b*b*(b*b))+succ m))
      (principalModel q J (reportStage q J u) (centeredVertex J b H a j)) εn (unit m)) :
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (chartOrigin J)
        (append (untwistedRoots q J (tableStage (decayPrecision q d a b j H m) q d J b))
          (principalRoots q J u))
        (twistedRoots q d J (tableStage (decayPrecision q d a b j H m) q d J b))
        (centeredVertex J b H a j))
      (windowSide K (chartPole (chartOrigin J) rb) κ
        (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (chartPoint (chartOrigin J) (centeredVertex J b H a j)) (mellinQuadrature q d a b j H m))
      (one*(one+(b*b*(b*b))*(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+
        (εn+splitTransferCost q J)+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))))) (unit m) := by
  have ha : Γ ⊢[PRAAx] lt b a :=
    le_trans (show Γ ⊢[PRAAx] le (succ b) (two*b) by ipra_le! with [hb]) hleft
  have hright : Γ ⊢[PRAAx] le a (num 4*b) :=
    le_trans h3 (le_of_eq_add (d := b) (by ipra_ring))
  exact far_right_point_concrete q d J a b H j m (chartOrigin J) K rb κ (principalRoots q J u)
    (εn+splitTransferCost q J) hq hd ho hc hb hleft h3 hj hH (level_le_stage q d J a b H j m)
    (chart_point_inverse J a b j H hb (le_of_lt ha)) (chart_shift_inverse J a b j H hb ha)
    (chart_atom_factor J a b j H hb ha)
    (principal_link q J (reportLength u) b H a j m _ εn hq (report_length_large u) hb hleft hright
      hj hH (le_trans hu (report_stage_late q J u hq)) nameTable)

#print axioms far_right_point_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalClosed
