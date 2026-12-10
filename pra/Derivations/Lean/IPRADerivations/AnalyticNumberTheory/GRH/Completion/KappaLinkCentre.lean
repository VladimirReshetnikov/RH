import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterRow
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The stored centre of the window against the constant `κ = G(1)` of the model

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 56–58 (`logDerivMean`:
`φ(q)·G_q = Σ_ψ (logDeriv E_{ψχ_K} − logDeriv E_ψ) − 1`) and 64–65 (`c_q = re G_q(1)`), 395–400
(`G_q(1)` is real).

## The two sides

* The window's constant is the stored centre
  `center s q d J (table q d) = (Σ_{i ≤ count q} (retainedObservation s (q·d) e_i J −
  baseObservation s q i J) − 1)/φ(q)` (`PrimeRemainderCenterObservation`), `e_i = entry (table q d) i`
  the ordinal of the twist of the `i`-th character; each observation is a quotient of the two
  centre coefficients of one Taylor table at `s = 1`, at a stage that depends on the ordinal.
* The model asks `κ ≐ logMean f (rootSum Ru (length Ru) r1) (rootSum Rt (length Rt) r1)`
  (`PoleSumAlgebra.regular_eq_reference`, hypothesis `hκ`), with `r1 = chartOne r0` the chart
  coordinate of `s = 1`, `logMean f Su St = ((St − Su) − 1)·(1/f)`, and
  `Ru = append (untwistedRoots q J k) (principalRoots q J u)`, `Rt = twistedRoots q d J k`
  (`FarRightPrincipalClosed.far_right_point_closed`): ONE stage `k` for all nonprincipal splits of
  both levels and a report stage for the principal split.

## Results

With `z₁ = polePoint J` and a split stage `k` with `clock t ≐ k + 1` for a name index `t` (for
instance `k = splitStageOf t = t + 542`; the stage `k` may also be a report stage of the principal
table, so that all splits have one common stage):

* `row_against_blocks`, `last_row_against_blocks`: each row of the centre against the difference of
  the root sums of the two blocks of roots it corresponds to;
* `centre_sum_against_roots`: `|Σ_i row_i − (Σ_{Rt} 1/(z₁ − r) − Σ_{Ru} 1/(z₁ − r))| ≤ linkError/2^m`;
* `kappa_link`: for `p + 4 ≤ s`, `m ≤ p`, `linkClock p q J ≤ t`, `linkClock p (q·d) J ≤ t`,
  `clock t ≐ k + 1`,
  `quotientClock s q J ≤ u` (principal), `2·8q ≤ 2^u`:

      `|center s q d J (table q d) − logMean φ(q) (Σ_{Ru}(z₁)) (Σ_{Rt}(z₁))| ≤ linkError q d J/2^m`,

  `linkError q d J = count q·((1 + tableCost (q·d) J) + (1 + tableCost q J))
      + ((1 + tableCost (q·d) J) + (1 + principalCost q J))`, independent of all stages;
* `kappa_link_model`: the same with the model's terms `f = naturalPoint (count q + 1)` and
  `r1 = chartOne (chartOrigin J)`.

The statement is an inequality, not the equation `hκ`: the stored centre is within `linkError/2^m`
of the root-sum constant. A model whose `κ` is the stored centre therefore differs from the model
regular at `s = 1` by that error times `1/(z − r1)`.

Not proved here (explicit hypotheses): `1 ≤ q`; `d` an odd prime prime to `q`; the stage conditions
listed above. The centre of the statement is the Gaussian rational `center`, before the rounding of
its real part to the denominator `(horizon)!` (`withCenterObservation`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GeneratedExponentTables (count)
open PrimeRemainderCenterObservation (retainedObservation principalObservation baseObservation
  base_retained base_principal rowBody center)
open PrimeRemainderCenterRow (row_at)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open ReferenceModelAlgebra (logMean)
open StandardGaussianFiniteFolds (naturalPoint)
open WeightedContourTables (chartOne)
open WeightedContourRH (chartOrigin)
open FarRightConcat (root_sum_congr blockSumBody blockData block_sum_at root_sum_fold
  root_sum_append)
open FarRightSums (rootsF levelData ordinals untwisted_block twisted_block ownRoots untwistedRoots
  twistedRoots)
open FarRightPrincipalClosed (principalRoots)
open KappaLinkSearch (sum_against_difference)
open KappaLinkRootSums (tableCost principalCost)
open KappaLinkCofinal (linkClock observation_against_roots
  principal_observation_against_roots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The blocks of the two concatenated root lists -/

/-- The value of the block-sum body at the twisted block `i`. -/
theorem twisted_block_value (q d J k z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockSumBody rootsF) i (blockData (table q d) (levelData (q*d) J k) z) ≐
      rootSum (ownRoots (q*d) (entry (table q d) i) J k)
        (length (ownRoots (q*d) (entry (table q d) i) J k)) z :=
  (block_sum_at rootsF (table q d) (levelData (q*d) J k) z i).eqTrans
    (root_sum_congr (twisted_block q d J k i) (congrFst (twisted_block q d J k i)) (.eqRefl z))

/-- The value of the block-sum body at the untwisted block `i < count q`. -/
theorem untwisted_block_value (q J k z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] inst2 (blockSumBody rootsF) i (blockData (ordinals (count q)) (levelData q J k) z) ≐
      rootSum (ownRoots q i J k) (length (ownRoots q i J k)) z :=
  (block_sum_at rootsF (ordinals (count q)) (levelData q J k) z i).eqTrans
    (root_sum_congr (untwisted_block q J k i hi) (congrFst (untwisted_block q J k i hi)) (.eqRefl z))

/-! ### The rows of the centre -/

/-- **A row `i < count q` of the centre**: the observation of the twist minus the observation of
the `i`-th nonprincipal character, against the difference of the root sums of the two blocks. -/
theorem row_against_blocks (p s t k m q d J i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p q J) t) (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J) t)
    (hst : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.clock t ≐ succ k)
    (hm : Γ ⊢[PRAAx] le m p) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 rowBody i (pairT (pairT q d) (pairT (pairT J s) (table q d))))
      (qsub
        (inst2 (blockSumBody rootsF) i
          (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
        (inst2 (blockSumBody rootsF) i
          (blockData (ordinals (count q)) (levelData q J k) (polePoint J))))
      ((one+tableCost (q*d) J)+(one+tableCost q J)) (unit m) := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  have live := (twist_table_live q d i hq hd ho hc (Order.lt_succ_of_le (le_of_lt hi))).andE₁
  have a := observation_against_roots p s t k m (q*d) (entry (table q d) i) J hqd live hs htd
    hst hm
  have b := observation_against_roots p s t k m q i J hq hi hs ht hst hm
  exact distance_congr
    ((qsub_congr (.eqRefl _) (base_retained s q i J hi).eqSymm).eqTrans
      (row_at s q d J (table q d) i).eqSymm)
    (qsub_congr (twisted_block_value q d J _ _ i).eqSymm
      (untwisted_block_value q J _ _ i hi).eqSymm)
    (.eqRefl _) (.eqRefl _) (difference_distance _ _ _ _ _ _ _ (unit_positive m) a b)

/-- **The last row of the centre**: the observation of the twist of the principal character minus
the observation of the table of `(s − 1)·L(s, χ₀)`. -/
theorem last_row_against_blocks (p s t k u m q d J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J) t)
    (hst : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.clock t ≐ succ k)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 rowBody (count q) (pairT (pairT q d) (pairT (pairT J s) (table q d))))
      (qsub
        (inst2 (blockSumBody rootsF) (count q)
          (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
        (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J)))
      ((one+tableCost (q*d) J)+(one+principalCost q J)) (unit m) := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  have live := (twist_table_live q d (count q) hq hd ho hc
    (Order.lt_succ_of_le (le_refl (count q)))).andE₁
  have a := observation_against_roots p s t k m (q*d) (entry (table q d) (count q)) J hqd live hs
    htd hst hm
  have hms : Γ ⊢[PRAAx] le m s := le_trans hm (le_trans (le_add_right p (num 4)) hs)
  have b := principal_observation_against_roots s u m q J hq hu small hms
  exact distance_congr
    ((qsub_congr (.eqRefl _) (base_principal s q (count q) J (.eqRefl _)).eqSymm).eqTrans
      (row_at s q d J (table q d) (count q)).eqSymm)
    (qsub_congr (twisted_block_value q d J _ _ (count q)).eqSymm (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (difference_distance _ _ _ _ _ _ _ (unit_positive m) a b)

/-! ### The sum -/

/-- The numerator of the error of the link: independent of the stages. -/
def linkError (q d J : PTm n) : PTm n :=
  count q*((one+tableCost (q*d) J)+(one+tableCost q J))+
    ((one+tableCost (q*d) J)+(one+principalCost q J))

private theorem regroup (A B a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub A B) (qsub a b) ≐ qsub (qadd A a) (qadd B b) := by
  ipra_gauss_eq

/-- **The sum of the rows of the centre against the difference of the two root sums at `s = 1`.** -/
theorem centre_sum_against_roots (p s t k u m q d J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p q J) t) (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J) t)
    (hst : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.clock t ≐ succ k)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded
      (sum rowBody (succ (count q)) (pairT (pairT q d) (pairT (pairT J s) (table q d))))
      (qsub
        (rootSum (twistedRoots q d J k)
          (length (twistedRoots q d J k)) (polePoint J))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u)))
          (polePoint J)))
      (linkError q d J) (unit m) := by
  have hU := unit_positive (Γ := Γ) m
  have rows := sum_against_difference rowBody (blockSumBody rootsF) (blockSumBody rootsF)
    (count q) (pairT (pairT q d) (pairT (pairT J s) (table q d)))
    (blockData (table q d) (levelData (q*d) J k) (polePoint J))
    (blockData (ordinals (count q)) (levelData q J k) (polePoint J))
    ((one+tableCost (q*d) J)+(one+tableCost q J)) (unit m) hU
    (fun o => row_against_blocks (Γ := lt o (count q) :: Γ) p s t k m q d J o hq.wk hd.wk ho.wk
      hc.wk hs.wk ht.wk htd.wk hst.wk hm.wk Prf.hyp0)
  have last := last_row_against_blocks p s t k u m q d J hq hd ho hc hs htd hst hu small hm
  have total := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU rows last
  have left : Γ ⊢[PRAAx]
      sum rowBody (succ (count q)) (pairT (pairT q d) (pairT (pairT J s) (table q d))) ≐
      qadd (sum rowBody (count q) (pairT (pairT q d) (pairT (pairT J s) (table q d))))
        (inst2 rowBody (count q) (pairT (pairT q d) (pairT (pairT J s) (table q d)))) :=
    GaussianRationalFiniteSum.sum_succ rowBody (count q) _
  have eT : Γ ⊢[PRAAx]
      rootSum (twistedRoots q d J k)
        (length (twistedRoots q d J k)) (polePoint J) ≐
      qadd (sum (blockSumBody rootsF) (count q)
          (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
        (inst2 (blockSumBody rootsF) (count q)
          (blockData (table q d) (levelData (q*d) J k) (polePoint J))) :=
    (root_sum_fold rootsF (table q d) (levelData (q*d) J k) (polePoint J)
      (succ (count q))).eqTrans (GaussianRationalFiniteSum.sum_succ (blockSumBody rootsF) (count q) _)
  have eU : Γ ⊢[PRAAx]
      rootSum (append (untwistedRoots q J k) (principalRoots q J u))
        (length (append (untwistedRoots q J k) (principalRoots q J u)))
        (polePoint J) ≐
      qadd (sum (blockSumBody rootsF) (count q)
          (blockData (ordinals (count q)) (levelData q J k) (polePoint J)))
        (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J)) :=
    (root_sum_append (untwistedRoots q J k) (principalRoots q J u)
      (polePoint J)).eqTrans
      (qadd_congr (root_sum_fold rootsF (ordinals (count q)) (levelData q J k)
        (polePoint J) (count q)) (.eqRefl _))
  exact distance_congr left.eqSymm
    ((regroup _ _ _ _).eqTrans (qsub_congr eT.eqSymm eU.eqSymm)) (.eqRefl _) (.eqRefl _) total

/-! ### The centre against the root-sum constant -/

private theorem totient_reciprocal_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint (phi q))) one one := by
  have hphi : Γ ⊢[PRAAx] le one (phi q) := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower (naturalPoint (phi q)) one one :=
    lower_from_representation (naturalPoint (phi q)) (radiusNumerator (phi q)) one one one
      (le_refl _) (le_refl _) (radius_represents (phi q) one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm (phi q)).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  exact inverse_bound (naturalPoint (phi q)) one one (le_refl _) (le_refl _) floor

/-- **The stored centre against the root-sum constant of the model at `s = 1`.** -/
theorem kappa_link (p s t k u m q d J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p q J) t) (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J) t)
    (hst : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.clock t ≐ succ k)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (center s q d J (table q d))
      (logMean (naturalPoint (phi q))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u)))
          (polePoint J))
        (rootSum (twistedRoots q d J k)
          (length (twistedRoots q d J k)) (polePoint J)))
      (linkError q d J) (unit m) := by
  have hU := unit_positive (Γ := Γ) m
  have near := centre_sum_against_roots p s t k u m q d J hq hd ho hc hs ht htd hst hu small hm
  have delta := difference_distance _ _ qone qone (linkError q d J) zero (unit m) hU near
    (distance_refl_zero qone (unit m) hU)
  have scale := distance_mul_left_one hU (totient_reciprocal_bound q hq) delta
  exact distance_congr (qmul_commutative _ _) (qmul_commutative _ _)
    (by ipra_ring : Γ ⊢[PRAAx] one*(linkError q d J+zero) ≐ linkError q d J) (.eqRefl _) scale

/-- The chart coordinate of `s = 1` of the model is the point where the centre is observed. -/
theorem pole_point_chart (J : PTm n) : Γ ⊢[PRAAx] polePoint J ≐ chartOne (chartOrigin J) :=
  (pole_point_eq_vertex J).eqTrans
    ((FarRightPrincipalChart.pole_vertex J).eqTrans (FarRightPrincipalChart.pole_chart_one J).eqSymm)

/-- **The same in the terms of the model**: `f = naturalPoint (count q + 1)`,
`r1 = chartOne (chartOrigin J)`. -/
theorem kappa_link_model (p s t k u m q d J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p q J) t) (htd : Γ ⊢[PRAAx] le (linkClock p (q*d) J) t)
    (hst : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.clock t ≐ succ k)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (center s q d J (table q d))
      (logMean (naturalPoint (succ (count q)))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u)))
          (chartOne (chartOrigin J)))
        (rootSum (twistedRoots q d J k)
          (length (twistedRoots q d J k)) (chartOne (chartOrigin J))))
      (linkError q d J) (unit m) := by
  have hf : Γ ⊢[PRAAx] naturalPoint (phi q) ≐ naturalPoint (succ (count q)) := by
    ipra_congr (naturalPoint (var 0) : PTm 1)
      with [(RetainedCharacterCardinality.augmented_count_eq_totient q hq).eqSymm]
  have hz := pole_point_chart (Γ := Γ) J
  have e : Γ ⊢[PRAAx]
      logMean (naturalPoint (phi q))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u)))
          (polePoint J))
        (rootSum (twistedRoots q d J k)
          (length (twistedRoots q d J k)) (polePoint J)) ≐
      logMean (naturalPoint (succ (count q)))
        (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
          (length (append (untwistedRoots q J k) (principalRoots q J u)))
          (chartOne (chartOrigin J)))
        (rootSum (twistedRoots q d J k)
          (length (twistedRoots q d J k)) (chartOne (chartOrigin J))) := by
    ipra_congr (logMean (var 0) (var 1) (var 2) : PTm 3)
      with [hf, root_sum_congr (.eqRefl _) (.eqRefl _) hz, root_sum_congr (.eqRefl _) (.eqRefl _) hz]
      using [ReferenceModelAlgebra.subst_logMean]
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (kappa_link p s t k u m q d J hq hd ho hc hs ht htd hst hu small hm)

#print axioms centre_sum_against_roots
#print axioms kappa_link
#print axioms kappa_link_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCentre
