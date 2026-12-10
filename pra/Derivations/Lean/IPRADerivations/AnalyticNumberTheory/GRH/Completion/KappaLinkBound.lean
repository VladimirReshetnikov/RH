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
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_sum bounded_difference_one
  qone_bounded reciprocal)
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
  have inner := (center_admitted (Γ := Γ) J).andE₂
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator Q) :=
    positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive Q)
  have hU := unit_positive (Γ := Γ) (succ k)
  have hlog : Γ ⊢[PRAAx] bounded (logValue (ownTable Q o J k) (polePoint J))
      (derivativeCap Q J*(num 8*denominator Q)) one :=
    bounded_product_one (split_source_derivative_bounded Q o J k (polePoint J) hQ' ho inner)
      (inverse_bound _ one (num 8*denominator Q) (le_refl one) hB
        (pole_scheduled Q o J (succ k) hQ ho hk))
  have d := distance_symmetric _ _ _ _ hU (own_log_derivative_at_one Q o J k hQ ho hk)
  have nb := norm_from_distance _ _ (tableCost Q J) (unit (succ k))
    (derivativeCap Q J*(num 8*denominator Q)) one hU (le_refl one) d hlog
  have cs := cost_small (Γ := Γ) Q J (succ k) hk
  have hrad : Γ ⊢[PRAAx] le
      ((tableCost Q J*one+derivativeCap Q J*(num 8*denominator Q)*unit (succ k))*one)
      ((derivativeCap Q J*(num 8*denominator Q)+one)*(unit (succ k)*one)) := by
    ipra_le sl cs
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU (le_refl one)) (le_refl one) hrad nb

/-- **The root sum at `s = 1` of the split of the principal table is bounded independently of the
stage.** -/
theorem principal_root_sum_bounded (q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hpc : Γ ⊢[PRAAx] le (principalCost q J) (unit u)) :
    Γ ⊢[PRAAx] bounded
      (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J))
      (principalCap q J) one := by
  have hL := report_length_large (Γ := Γ) u
  have hB : Γ ⊢[PRAAx] le one (num 8*q) := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hU := unit_positive (Γ := Γ) (reportStage q J u)
  have small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u) :=
    le_trans (show Γ ⊢[PRAAx] le (two*(num 8*q))
      (two*(num 8*q)+PrincipalRightUniformDerivative.derivativeCap q J*(two*(num 8*q)*(num 8*q)))
      from le_add_right _ _) hpc
  have hnear : Γ ⊢[PRAAx] bounded (polePoint J) (PrincipalRightUniformDerivative.innerNumerator J)
      (num 8) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
        (le_congr (.eqRefl _) (Common.mul_one_right two).eqSymm Common.one_le_two)
        (le_of_eq_add (d := num 3) (by ipra_ring)) (zero_le _) (zero_le _))
  have hlog : Γ ⊢[PRAAx] bounded
      (logValue (PrincipalTaylorSplit.source q J (reportStage q J u)) (polePoint J))
      (PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)) one :=
    bounded_product_one
      (PrincipalRightUniformDerivative.scheduled_derivative_bounded q J _ (polePoint J) hq hnear)
      (inverse_bound _ one (num 8*q) (le_refl one) hB
        (lower_weaken _ one (num 8*q) (num 3) (num 8*q) hB hB
          (mul_le_mul_right (num 8*q) (Common.one_le_succ (num 2)))
          (stored_pole_lower q J (reportLength u) hq hL)))
  have d := distance_symmetric _ _ _ _ hU (principal_log_derivative_at_one q J u hq small)
  have nb := norm_from_distance _ _ (principalCost q J) (unit (reportStage q J u))
    (PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)) one hU (le_refl one) d hlog
  have cs : Γ ⊢[PRAAx] le (principalCost q J) (unit (reportStage q J u)) :=
    le_trans hpc (unit_monotone (report_stage_late q J u hq))
  have hrad : Γ ⊢[PRAAx] le
      ((principalCost q J*one+PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)*
        unit (reportStage q J u))*one)
      ((PrincipalRightUniformDerivative.derivativeCap q J*(num 8*q)+one)*
        (unit (reportStage q J u)*one)) := by
    ipra_le sl cs
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU (le_refl one)) (le_refl one) hrad nb

/-- **The twisted root sum at `s = 1`.** -/
theorem twisted_root_sum_bounded (q d J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hkd : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k)) :
    Γ ⊢[PRAAx] bounded
      (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (polePoint J))
      (succ (count q)*blockCap (q*d) J) one := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  exact bound_congr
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
      (kappaCap q d J) one := by
  have bt := twisted_root_sum_bounded q d J k hq hd ho hc hkd
  have bn := untwisted_root_sum_bounded q J k hq hk
  have bp := principal_root_sum_bounded q J u hq hpc
  have bu : Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
        (length (append (untwistedRoots q J k) (principalRoots q J u))) (polePoint J))
      (count q*blockCap q J+principalCap q J) one :=
    bound_congr (root_sum_append _ _ _).eqSymm
      (congrAdd (Common.mul_one_right _) (Common.mul_one_right _)) (one_mul one)
      (bounded_sum _ _ _ _ _ _ (le_refl one) (le_refl one) bn bp)
  have b1 := bounded_difference_one (bounded_difference_one bt bu) qone_bounded
  have b2 := bounded_product_one b1 (natural_reciprocal_bound (count q))
  exact bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) b2

#print axioms own_root_sum_bounded
#print axioms principal_root_sum_bounded
#print axioms kappa_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkBound
