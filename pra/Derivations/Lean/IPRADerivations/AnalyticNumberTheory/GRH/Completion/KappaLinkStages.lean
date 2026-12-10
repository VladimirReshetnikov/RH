import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkBound

/-!
# One common stage for the margins, the root sums at `s = 1`, the link and the bound

The statements of `KappaLinkCollar`, `KappaLinkRootSums`, `KappaLinkCentre`, `KappaLinkBound` have
two kinds of stage conditions:

* nonprincipal tables (the level `q` and the level `q·d` of the twists): EVERY stage past a clock,
  `clock (marginIndex Q J) ≤ stage` (`marginIndex Q J = binaryLength (quotientCost Q J) + 8`;
  the clock depends on the level `Q` and the chart `J`, not on the ordinal);
* the principal table: ONLY the report stages `reportStage q J u = reportSplitStage q J
  (reportLength u) + 1` (the margin at `s = 1` of the table of `(s − 1)·L(s, χ₀)` is proved from
  the raw report sample of that stage), every level `u`.

Since the first kind holds at every late stage, the nonprincipal splits can be taken at the report
stage of the principal table: `commonStage q J u = reportSplitStage q J (reportLength u)`, the
stage of the split of the principal table of level `u`. Then ALL root lists of the model are the
roots of splits of the same stage, of tables of the stage `reportStage q J u`.

* `common_stage_late`: `clock (marginIndex Q J) ≤ u` gives the nonprincipal stage condition at
  `commonStage q J u`;
* `commonIndex q J u = reportStage q J u − 543`, `common_index_clock`: for `543 ≤ u`,
  `clock (commonIndex q J u) ≐ commonStage q J u + 1` (the name index of the common stage);
  `common_index_late`: `a + 543 ≤ u` gives `a ≤ commonIndex q J u`;
* `own_table_margin_below_one`: the margin of `KappaLinkCollar.margin_below_one` for the table
  `ownTable q o J k` that the split of stage `k` factors;
* `margin_below_one_product_common`: the product over all characters modulo `q` of the tables of
  the stage `reportStage q J u` at the real point `1 − 1/(N+1)`;
* `root_sums_at_one_common`, `kappa_bound_common`, `kappa_link_common`: the statements of
  `KappaLinkRootSums.root_sums_at_one`, `KappaLinkBound.kappa_bound`,
  `KappaLinkCentre.kappa_link_model` with every split at the stage `commonStage q J u`.

Not proved here (explicit hypotheses): `1 ≤ q`; `d` an odd prime prime to `q`; the size of `N`; the
conditions `p + 4 ≤ s`, `m ≤ p` of the link; and lower bounds of the level `u` by explicit terms:
`clock (marginIndex q J) ≤ u`, `clock (marginIndex (q·d) J) ≤ u`, `principalCost q J ≤ 2^u`
(`2·8q ≤ 2^u`), and for the link `linkClock p q J + 543 ≤ u`, `linkClock p (q·d) J + 543 ≤ u`,
`quotientClock s q J ≤ u` (the principal clock of the centre). Every stage condition is thus a lower
bound of the one level `u`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkStages

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CountedDiskPrincipalPoleCollar (polePoint)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open MellinTwistModel (twistedCharacterSum)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large
  report_stage_late)
open PrimeRemainderTwistOrdinal (table)
open PrimeWindowTowerCharactersSum (characterSum quotientData)
open ReferenceModelAlgebra (logMean)
open RetainedLocalAxisMargin (denominator radiusDenominator)
open RetainedTaylorEvaluationName (clock)
open SplitLogDerivModel (logValue)
open StandardGaussianFiniteFolds (naturalPoint)
open WeightedContourTables (chartOne)
open WeightedContourRH (chartOrigin)
open FarRightSums (ownTable untwistedRoots twistedRoots)
open FarRightPrincipalClosed (principalRoots)
open KappaLinkCollar (marginIndex belowOne valueBody margin_below_one margin_below_one_product)
open KappaLinkRootSums (tableCost principalCost root_sums_at_one)
open KappaLinkCofinal (linkClock)
open KappaLinkCentre (linkError kappa_link_model)
open KappaLinkBound (kappaCap kappa_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stage of the split of the principal table of the level `u`: the common stage of all
splits. -/
def commonStage (q J u : PTm n) : PTm n := reportSplitStage q J (reportLength u)

/-- The nonprincipal stage condition at the common stage, from the size of the level. -/
theorem common_stage_late (Q q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) u) :
    Γ ⊢[PRAAx] le (clock (marginIndex Q J)) (succ (commonStage q J u)) :=
  le_trans hu (report_stage_late q J u hq)

/-- The name index of the common stage. -/
def commonIndex (q J u : PTm n) : PTm n := monus (reportStage q J u) (num 543)

theorem common_index_clock (q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h543 : Γ ⊢[PRAAx] le (num 543) u) :
    Γ ⊢[PRAAx] clock (commonIndex q J u) ≐ succ (commonStage q J u) :=
  ((eq_add_of_le (le_trans h543 (report_stage_late q J u hq))).eqTrans
    (by unfold clock commonIndex; ipra_ring)).eqSymm

/-- A name index `a` with `a + 543 ≤ u` is at most the name index of the common stage. -/
theorem common_index_late (a q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] le (a+num 543) u) : Γ ⊢[PRAAx] le a (commonIndex q J u) := by
  have hR : Γ ⊢[PRAAx] le (a+num 543) (reportStage q J u) :=
    le_trans h (report_stage_late q J u hq)
  have h543 : Γ ⊢[PRAAx] le (num 543) (reportStage q J u) :=
    le_trans (le_add_left (num 543) a) hR
  have e := natEq (eq_add_of_le h543)
  show Γ ⊢[PRAAx] le a (monus (reportStage q J u) (num 543))
  ipra_le sl hR with e

/-- **The margin at `1 − 1/(N+1)` of the table that the split of stage `k` factors.** -/
theorem own_table_margin_below_one (q o J N k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k)) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable q o J k) (belowOne J N)) one (num 8*denominator q) :=
  margin_below_one q o J N (succ k) hq ho hN hfar hk

/-- **The product over all characters modulo `q` at `1 − 1/(N+1)`, all tables at the stage
`reportStage q J u`.** -/
theorem margin_below_one_product_common (q J u N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hfarP : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q J) (succ N))
    (hu : Γ ⊢[PRAAx] le (clock (marginIndex q J)) u) :
    Γ ⊢[PRAAx] lower
      (qmul (qprod valueBody (count q) (quotientData q J (reportStage q J u) (belowOne J N)))
        (evaluate (PrincipalTaylorSplit.source q J (reportStage q J u)) (belowOne J N)))
      (one*two) (pw (num 8*denominator q) (count q)*(num 8*q)) :=
  margin_below_one_product q J (reportLength u) N (reportStage q J u) hq (report_length_large u)
    hN hfar hfarP (le_trans hu (report_stage_late q J u hq))

/-- **The root sums at `s = 1` with every split at the common stage.** -/
theorem root_sums_at_one_common (q d J u m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hu : Γ ⊢[PRAAx] le (clock (marginIndex q J)) u)
    (hud : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m u) :
    (Γ ⊢[PRAAx] distanceBounded
      (qsub (logValue (PrincipalTaylorSplit.source q J (reportStage q J u)) (polePoint J))
        (characterSum q J (reportStage q J u) (polePoint J)))
      (rootSum (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u))
        (length (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u)))
        (polePoint J))
      (principalCost q J+count q*tableCost q J) (unit m)) ∧
    (Γ ⊢[PRAAx] distanceBounded (twistedCharacterSum q d J (reportStage q J u) (polePoint J))
      (qnegative (rootSum (twistedRoots q d J (commonStage q J u))
        (length (twistedRoots q d J (commonStage q J u))) (polePoint J)))
      (succ (count q)*tableCost (q*d) J) (unit (reportStage q J u))) :=
  root_sums_at_one q d J (commonStage q J u) u m hq hd ho hc (common_stage_late q q J u hq hu)
    (common_stage_late (q*d) q J u hq hud) small (le_trans hm (report_stage_late q J u hq)) hm

/-- **The bound of the root-sum constant with every split at the common stage.** -/
theorem kappa_bound_common (q d J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hu : Γ ⊢[PRAAx] le (clock (marginIndex q J)) u)
    (hud : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) u)
    (hpc : Γ ⊢[PRAAx] le (principalCost q J) (unit u)) :
    Γ ⊢[PRAAx] bounded
      (logMean (naturalPoint (succ (count q)))
        (rootSum (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u))
          (length (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u)))
          (polePoint J))
        (rootSum (twistedRoots q d J (commonStage q J u))
          (length (twistedRoots q d J (commonStage q J u))) (polePoint J)))
      (kappaCap q d J) one :=
  kappa_bound q d J (commonStage q J u) u hq hd ho hc (common_stage_late q q J u hq hu)
    (common_stage_late (q*d) q J u hq hud) hpc

/-- **The stored centre against the root-sum constant of the model, every split at the common
stage.** -/
theorem kappa_link_common (p s u m q d J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p q J+num 543) u)
    (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J+num 543) u)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (center s q d J (table q d))
      (logMean (naturalPoint (succ (count q)))
        (rootSum (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u))
          (length (append (untwistedRoots q J (commonStage q J u)) (principalRoots q J u)))
          (chartOne (chartOrigin J)))
        (rootSum (twistedRoots q d J (commonStage q J u))
          (length (twistedRoots q d J (commonStage q J u))) (chartOne (chartOrigin J))))
      (linkError q d J) (unit m) :=
  kappa_link_model p s (commonIndex q J u) (commonStage q J u) u m q d J hq hd ho hc hs
    (common_index_late _ q J u hq ht) (common_index_late _ q J u hq htd)
    (common_index_clock q J u hq (le_trans (le_add_left (num 543) _) ht)) hu small hm

#print axioms margin_below_one_product_common
#print axioms root_sums_at_one_common
#print axioms kappa_bound_common
#print axioms kappa_link_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkStages
