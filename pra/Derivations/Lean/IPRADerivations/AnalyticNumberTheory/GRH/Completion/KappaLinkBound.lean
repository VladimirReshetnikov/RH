import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkCentre

/-!
# A stage-independent bound of the root-sum constant `κ = G(1)`

`z₁ = polePoint J` is the chart point of `s = 1`. With
`Ru = append (untwistedRoots q J k) (principalRoots q J u)`, `Rt = twistedRoots q d J k`, the model
asks `κ ≐ logMean f (Σ_{Ru} 1/(z₁ − r)) (Σ_{Rt} 1/(z₁ − r))`, `f = count q + 1`
(`PoleSumAlgebra.regular_eq_reference`). Although the root lists grow with the stage, their root
sums at `s = 1` are bounded independently of it: each is within the split error (at most one) of
the logarithmic derivative of its table, which is at most slope/margin.

* `blockCap Q J = derivativeCap Q J·(8·denominator Q) + 1`,
  `principalCap q J = derivativeCap q J·(8q) + 1` (the principal `derivativeCap`);
* `own_root_sum_bounded`: `|Σ_i 1/(z₁ − R_i)| ≤ blockCap Q J` for `R = ownRoots Q o J k`,
  `clock (marginIndex Q J) ≤ k + 1`;
* `principal_root_sum_bounded`: `|Σ_i 1/(z₁ − Rp_i)| ≤ principalCap q J` for
  `Rp = principalRoots q J u`, `principalCost q J ≤ 2^u`;
* `twisted_root_sum_bounded`, `untwisted_root_sum_bounded`: the concatenated lists, with the
  bounds `(count q + 1)·blockCap (q·d) J` and `count q·blockCap q J`;
* `kappa_bound`:

      `|logMean (count q + 1) (Σ_{Ru}(z₁)) (Σ_{Rt}(z₁))| ≤ kappaCap q d J`,
      `kappaCap q d J = (count q + 1)·blockCap (q·d) J + (count q·blockCap q J + principalCap q J) + 1`.

  The bound depends on `q`, `d`, `J` only (the twisted side through `q·d`).

Not proved here (explicit hypotheses): `1 ≤ q`; `d` an odd prime prime to `q`; the stage conditions
`clock (marginIndex q J) ≤ k + 1`, `clock (marginIndex (q·d) J) ≤ k + 1`, `principalCost q J ≤ 2^u`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_sum bounded_difference_one
  qone_bounded)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianReconstructionRoots (norm_from_distance)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large
  report_stage_late)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open ReferenceModelAlgebra (logMean)
open RetainedLocalAxisMargin (denominator denominator_positive)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorUniformDerivativeBound (derivativeCap split_source_derivative_bounded)
open SplitLogDerivModel (logValue)
open StandardGaussianFiniteFolds (naturalPoint)
open FarRightConcat (blockSumBody blockData root_sum_fold root_sum_append)
open FarRightLinks (natural_reciprocal_bound)
open FarRightSums (rootsF levelData ordinals ownTable ownRoots untwistedRoots twistedRoots)
open FarRightPrincipalClosed (principalRoots)
open KappaLinkSearch (sum_bounded_of_terms)
open KappaLinkCollar (marginIndex pole_scheduled)
open KappaLinkRootSums (tableCost principalCost cost_small own_log_derivative_at_one
  principal_log_derivative_at_one)
open KappaLinkCentre (twisted_block_value untwisted_block_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound of the root sum at `s = 1` of the split of one nonprincipal table of the level `Q`. -/
def blockCap (Q J : PTm n) : PTm n := derivativeCap Q J*(num 8*denominator Q)+one

/-- The bound of the root sum at `s = 1` of the split of the principal table. -/
def principalCap (q J : PTm n) : PTm n :=
  PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)+one

/-- **The root sum at `s = 1` of the split of one nonprincipal table is bounded independently of
the stage.** -/
theorem own_root_sum_bounded (Q o J k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) (succ k)) :
    Γ ⊢[PRAAx] bounded (rootSum (ownRoots Q o J k) (length (ownRoots Q o J k)) (polePoint J))
      (blockCap Q J) one := by
  have hQ' : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le hQ
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator Q) := by
    ipra_le! with [denominator_positive (Γ := Γ) Q]
  have hU := unit_positive (Γ := Γ) (succ k)
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU (le_refl one)) (le_refl one) ?_
    (norm_from_distance _ _ (tableCost Q J) (unit (succ k))
      (derivativeCap Q J*(num 8*denominator Q)) one hU (le_refl one)
      (distance_symmetric _ _ _ _ hU (own_log_derivative_at_one Q o J k hQ ho hk))
      (bounded_product_one
        (split_source_derivative_bounded Q o J k (polePoint J) hQ' ho (center_admitted (Γ := Γ) J).andE₂)
        (inverse_bound _ one (num 8*denominator Q) (le_refl one) hB
          (pole_scheduled Q o J (succ k) hQ ho hk))))
  ipra_le! with [cost_small (Γ := Γ) Q J (succ k) hk] using [blockCap]

/-- **The root sum at `s = 1` of the split of the principal table is bounded independently of the
stage.** -/
theorem principal_root_sum_bounded (q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hpc : Γ ⊢[PRAAx] le (principalCost q J) (unit u)) :
    Γ ⊢[PRAAx] bounded
      (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J))
      (principalCap q J) one := by
  have hL := report_length_large (Γ := Γ) u
  have hB : Γ ⊢[PRAAx] le one (num 8*q) := by ipra_le! with [hq]
  have hU := unit_positive (Γ := Γ) (reportStage q J u)
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU (le_refl one)) (le_refl one) ?_
    (norm_from_distance _ _ (principalCost q J) (unit (reportStage q J u))
      (PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)) one hU (le_refl one)
      (distance_symmetric _ _ _ _ hU
        (principal_log_derivative_at_one q J u hq (by ipra_le! with [hpc] using [principalCost])))
      (bounded_product_one
        (PrincipalRightUniformDerivative.scheduled_derivative_bounded q J _ (polePoint J) hq
          (bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
            (centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
              (by ipra_le!) (by ipra_le!) (zero_le _) (zero_le _))))
        (inverse_bound _ one (num 8*q) (le_refl one) hB
          (lower_weaken _ one (num 8*q) (num 3) (num 8*q) hB hB (by ipra_le! with [hq])
            (stored_pole_lower q J (reportLength u) hq hL)))))
  ipra_le! with [le_trans hpc (unit_monotone (report_stage_late q J u hq))] using [principalCap]

/-- **The twisted root sum at `s = 1`.** -/
theorem twisted_root_sum_bounded (q d J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hkd : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k)) :
    Γ ⊢[PRAAx] bounded
      (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (polePoint J))
      (succ (count q)*blockCap (q*d) J) one :=
  let hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  bound_congr
    (root_sum_fold rootsF (table q d) (levelData (q*d) J k) (polePoint J) (succ (count q))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (sum_bounded_of_terms (blockSumBody rootsF) (succ (count q))
      (blockData (table q d) (levelData (q*d) J k) (polePoint J)) (blockCap (q*d) J) one
      (le_refl one)
      (fun o => bound_congr (twisted_block_value q d J k (polePoint J) o).eqSymm (.eqRefl _)
        (.eqRefl _)
        (own_root_sum_bounded (q*d) (entry (table q d) o) J k hqd.wk
          (twist_table_live q d o hq.wk hd.wk ho.wk hc.wk Prf.hyp0).andE₁ hkd.wk)))

/-- **The root sum at `s = 1` of the nonprincipal untwisted roots.** -/
theorem untwisted_root_sum_bounded (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k)) :
    Γ ⊢[PRAAx] bounded
      (rootSum (untwistedRoots q J k) (length (untwistedRoots q J k)) (polePoint J))
      (count q*blockCap q J) one :=
  bound_congr
    (root_sum_fold rootsF (ordinals (count q)) (levelData q J k) (polePoint J) (count q)).eqSymm
    (.eqRefl _) (.eqRefl _)
    (sum_bounded_of_terms (blockSumBody rootsF) (count q)
      (blockData (ordinals (count q)) (levelData q J k) (polePoint J)) (blockCap q J) one
      (le_refl one)
      (fun o => bound_congr (untwisted_block_value q J k (polePoint J) o Prf.hyp0).eqSymm
        (.eqRefl _) (.eqRefl _) (own_root_sum_bounded q o J k hq.wk Prf.hyp0 hk.wk)))

/-- The stage-independent bound of the root-sum constant. -/
def kappaCap (q d J : PTm n) : PTm n :=
  succ (count q)*blockCap (q*d) J+(count q*blockCap q J+principalCap q J)+one

/-- **The root-sum constant `κ = G(1)` of the model is bounded independently of the stages.** -/
theorem kappa_bound (q d J k u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hkd : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k))
    (hpc : Γ ⊢[PRAAx] le (principalCost q J) (unit u)) :
    Γ ⊢[PRAAx] bounded
      (logMean (naturalPoint (succ (count q)))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u))) (polePoint J))
        (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (polePoint J)))
      (kappaCap q d J) one :=
  bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one
      (bounded_difference_one
        (bounded_difference_one (twisted_root_sum_bounded q d J k hq hd ho hc hkd)
          (bound_congr (root_sum_append _ _ _).eqSymm
            (congrAdd (Common.mul_one_right _) (Common.mul_one_right _)) (one_mul one)
            (bounded_sum _ _ _ _ _ _ (le_refl one) (le_refl one)
              (untwisted_root_sum_bounded q J k hq hk)
              (principal_root_sum_bounded q J u hq hpc))))
        qone_bounded)
      (natural_reciprocal_bound (count q)))

#print axioms own_root_sum_bounded
#print axioms principal_root_sum_bounded
#print axioms kappa_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkBound
