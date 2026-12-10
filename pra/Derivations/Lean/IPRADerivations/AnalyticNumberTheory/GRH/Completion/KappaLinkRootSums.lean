import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalClosed
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The logarithmic derivatives of the tables at `s = 1` against the root sums of the splits

`z₁ = polePoint J` is the chart point of `s = 1`. For a table `C`, `logValue C z = C'(z)/C(z)`; for a
root list `R`, `rootSum R (length R) z = Σ_i 1/(z − R_i)`.

* `tableCost Q J = 2B + M·2B·B`, `B = 8·denominator Q`, `M = derivativeCap Q J`
  (`RetainedLocalAxisMargin.denominator`, `RetainedTaylorUniformDerivativeBound.derivativeCap`);
  `principalCost q J` the same with `B = 8q` and the principal `derivativeCap`.
* `stage_unit`, `floor_small`, `cost_small`: for `k ≥ clock (marginIndex Q J)`:
  `16·quotientCost Q J ≤ 2^k`, `2·B ≤ 2^k`, `tableCost Q J ≤ 2^k`.
* `own_log_derivative_at_one`: for a nonprincipal ordinal `o < count Q` of a level `Q` and a split
  stage `k` with `clock (marginIndex Q J) ≤ k + 1`:

      `|C'(z₁)/C(z₁) − Σ_i 1/(z₁ − R_i)| ≤ tableCost Q J/2^(k+1)`,

  `C = ownTable Q o J k` (the table of stage `k + 1`), `R = ownRoots Q o J k` (the roots of its
  split). The margin is `KappaLinkCollar.pole_scheduled`, the slope the uniform cap, the split
  succeeds because `k ≥ 550`.
* `principal_log_derivative_at_one`: for the table `P = source q J (reportStage q J u)` of
  `(s − 1)·L(s, χ₀)` and `Rp = principalRoots q J u`, if `2·8q ≤ 2^u`:

      `|P'(z₁)/P(z₁) − Σ_i 1/(z₁ − Rp_i)| ≤ principalCost q J/2^(reportStage q J u)`

  (margin `CountedDiskPrincipalPoleCollar.stored_pole_lower`; the logarithmic derivative of the
  table of `(s − 1)·L` at `1` is the regular one).
* `untwisted_sum_at_one`, `twisted_sum_at_one`: the sums over the nonprincipal ordinals of the
  level `q` and over the twists of level `q·d`, against the concatenated lists
  `untwistedRoots q J k`, `twistedRoots q d J k`, with errors `count q·tableCost q J/2^(k+1)` and
  `(count q + 1)·tableCost (q·d) J/2^(k+1)`.
* `all_characters_sum_at_one`: all characters modulo `q`:

      `|(P'/P(z₁) + Σ_{o<count q} C_o'/C_o(z₁)) − Σ_{r ∈ Ru} 1/(z₁ − r)|
          ≤ (principalCost q J + count q·tableCost q J)/2^m`,

  `Ru = append (untwistedRoots q J k) (principalRoots q J u)`, for `m ≤ k + 1`, `m ≤ u`.
* `root_sums_at_one`: the last statement together with `twisted_sum_at_one`.

Not proved here (explicit hypotheses): `1 ≤ q`; `d` an odd prime prime to `q` (twisted side); the
stage conditions `clock (marginIndex q J) ≤ k + 1`, `clock (marginIndex (q·d) J) ≤ k + 1`
(nonprincipal tables: every late stage) and `2·8q ≤ 2^u` (principal table: only the report stages
`reportStage q J u`); `m ≤ k + 1`, `m ≤ u`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkRootSums

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone dyadic_weaken)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qadd)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinTwistModel (twistedCharacterSum)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large
  report_stage_late)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderRetainedLogDerivative (quotientCost)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersSum (characterSum)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open RetainedLocalAxisMargin (denominator denominator_positive)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorUniformDerivativeBound (derivativeCap split_source_derivative_bounded)
open SplitLogDerivModel (logValue)
open SplitLogDerivScheduled (nonprincipal_log_derivative principal_log_derivative)
open FarRightConcat (root_sum_append)
open FarRightSums (ownTable ownRoots untwistedRoots twistedRoots character_sum_against_roots
  twisted_sum_against_roots)
open FarRightPrincipalClosed (principalRoots)
open KappaLinkCollar (marginIndex margin_unit floor_le_cost pole_scheduled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The costs and the stage -/

/-- The numerator of the error of one nonprincipal table of the level `Q` at `s = 1`. -/
def tableCost (Q J : PTm n) : PTm n :=
  two*(num 8*denominator Q)+derivativeCap Q J*(two*(num 8*denominator Q)*(num 8*denominator Q))

/-- The numerator of the error of the principal table at `s = 1`. -/
def principalCost (q J : PTm n) : PTm n :=
  two*(num 8*q)+PrincipalRightUniformDerivative.derivativeCap q J*(two*(num 8*q)*(num 8*q))

/-- `16·quotientCost Q J ≤ 2^k` for `k ≥ clock (marginIndex Q J)`. -/
theorem stage_unit (Q J k : PTm n) (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) k) :
    Γ ⊢[PRAAx] le (num 16*quotientCost Q J) (unit k) := by
  have hb := (binary_length_correct (Γ := Γ) (quotientCost Q J)).andE₁
  have two543 : Γ ⊢[PRAAx] le two (pw two (num 543)) :=
    le_congr (pw_one two) (.eqRefl _) (unit_monotone (Common.one_le_succ (num 542)))
  have split : Γ ⊢[PRAAx] unit (clock (marginIndex Q J)) ≐
      pw two (binaryLength (quotientCost Q J))*num 256*pw two (num 543) :=
    (pw_add two (marginIndex Q J) (num 543)).eqTrans (congrMul (margin_unit Q J) (.eqRefl _))
  have core : Γ ⊢[PRAAx] le (num 16*quotientCost Q J)
      (pw two (binaryLength (quotientCost Q J))*num 256*pw two (num 543)) := by
    ipra_le 256 * 𝔞 (pw two (binaryLength (quotientCost Q J))) * sl two543 + 16 * sl hb +
      496 * 𝔞 (pw two (binaryLength (quotientCost Q J)))
  exact le_trans (le_congr (.eqRefl _) split.eqSymm core) (unit_monotone hk)

/-- `2·(8·denominator Q) ≤ 2^k` for `k ≥ clock (marginIndex Q J)`. -/
theorem floor_small (Q J k : PTm n) (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) k) :
    Γ ⊢[PRAAx] le (two*(num 8*denominator Q)) (unit k) := by
  have hc := floor_le_cost (Γ := Γ) Q J
  exact le_trans (by ipra_le 8 * sl hc + 8 * 𝔞 (quotientCost Q J)) (stage_unit Q J k hk)

theorem cost_le_sixteen (Q J : PTm n) :
    Γ ⊢[PRAAx] le (tableCost Q J) (num 16*quotientCost Q J) := by
  show Γ ⊢[PRAAx] le
    (two*(num 8*denominator Q)+derivativeCap Q J*(two*(num 8*denominator Q)*(num 8*denominator Q)))
    (num 16*(two*denominator Q+derivativeCap Q J*(two*denominator Q*(two*denominator Q)*two)))
  ipra_le 16 * 𝔞 (denominator Q)

/-- `tableCost Q J ≤ 2^k` for `k ≥ clock (marginIndex Q J)`: the error of one table is at most
one. -/
theorem cost_small (Q J k : PTm n) (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) k) :
    Γ ⊢[PRAAx] le (tableCost Q J) (unit k) :=
  le_trans (cost_le_sixteen Q J) (stage_unit Q J k hk)

/-- The split stage is at least `550`. -/
theorem stage_large (Q J k : PTm n) (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) (succ k)) :
    Γ ⊢[PRAAx] le (num 550) k := by
  have hk' : Γ ⊢[PRAAx] le (binaryLength (quotientCost Q J)+num 8+num 543) (succ k) := hk
  ipra_le sl hk' + 𝔞 (binaryLength (quotientCost Q J))

/-! ### One table at `s = 1` -/

/-- **A nonprincipal table at `s = 1` against the root sum of its split.** -/
theorem own_log_derivative_at_one (Q o J k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex Q J)) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (logValue (ownTable Q o J k) (polePoint J))
      (rootSum (ownRoots Q o J k) (length (ownRoots Q o J k)) (polePoint J))
      (tableCost Q J) (unit (succ k)) :=
  let hQ' : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le hQ
  let inner := (center_admitted (Γ := Γ) J).andE₂
  nonprincipal_log_derivative Q o J k (polePoint J) (num 8*denominator Q) (derivativeCap Q J)
    hQ' ho
    (RetainedHorizontalNonprincipalCenter.split_success Q o J k hQ ho (stage_large Q J k hk))
    (RetainedTaylorSplitQuotientError.report_anchor_disk J _ inner)
    (positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive Q))
    (pole_scheduled Q o J (succ k) hQ ho hk)
    (split_source_derivative_bounded Q o J k (polePoint J) hQ' ho inner)
    (floor_small Q J (succ k) hk)

/-- **The principal table at `s = 1` against the root sum of its split**, at the report stage of
the level `u`. -/
theorem principal_log_derivative_at_one (q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) :
    Γ ⊢[PRAAx] distanceBounded
      (logValue (PrincipalTaylorSplit.source q J (reportStage q J u)) (polePoint J))
      (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J))
      (principalCost q J) (unit (reportStage q J u)) :=
  let hL := report_length_large (Γ := Γ) u
  let hB : Γ ⊢[PRAAx] le one (num 8*q) := positive_product _ _ (Common.one_le_succ (num 7)) hq
  let hnear : Γ ⊢[PRAAx] bounded (polePoint J) (PrincipalRightUniformDerivative.innerNumerator J)
      (num 8) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
        (le_congr (.eqRefl _) (Common.mul_one_right two).eqSymm Common.one_le_two)
        (le_of_eq_add (d := num 3) (by ipra_ring)) (zero_le _) (zero_le _))
  principal_log_derivative q J (reportSplitStage q J (reportLength u)) (polePoint J) (num 8*q)
    (PrincipalRightUniformDerivative.derivativeCap q J)
    (CountedDiskPrincipalSplitCenter.report_split_success q J (reportLength u) hq hL)
    (RetainedTaylorSplitQuotientError.report_anchor_disk J _ (center_admitted (Γ := Γ) J).andE₂)
    hB
    (lower_weaken _ one (num 8*q) (num 3) (num 8*q) hB hB
      (mul_le_mul_right (num 8*q) (Common.one_le_succ (num 2)))
      (stored_pole_lower q J (reportLength u) hq hL))
    (PrincipalRightUniformDerivative.scheduled_derivative_bounded q J _ (polePoint J) hq hnear)
    (le_trans small (unit_monotone (report_stage_late q J u hq)))

/-! ### The sums over the characters -/

/-- **The nonprincipal characters modulo `q` at `s = 1`.** -/
theorem untwisted_sum_at_one (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (characterSum q J (succ k) (polePoint J))
      (qnegative (rootSum (untwistedRoots q J k) (length (untwistedRoots q J k)) (polePoint J)))
      (count q*tableCost q J) (unit (succ k)) :=
  character_sum_against_roots q J k (polePoint J) (tableCost q J) (unit (succ k))
    (unit_positive _) (fun o => own_log_derivative_at_one q o J k hq.wk Prf.hyp0 hk.wk)

/-- **The twisted characters (level `q·d`) at `s = 1`.** -/
theorem twisted_sum_at_one (q d J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (twistedCharacterSum q d J (succ k) (polePoint J))
      (qnegative (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (polePoint J)))
      (succ (count q)*tableCost (q*d) J) (unit (succ k)) :=
  let hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  twisted_sum_against_roots q d J k (polePoint J) (tableCost (q*d) J) (unit (succ k))
    (unit_positive _) (fun o => own_log_derivative_at_one (q*d) (entry (table q d) o) J k hqd.wk
      (twist_table_live q d o hq.wk hd.wk ho.wk hc.wk Prf.hyp0).andE₁ hk.wk)

private theorem append_identity (A B : PTm n) :
    Γ ⊢[PRAAx] qsub B (qnegative A) ≐ qadd A B := by
  ipra_gauss_eq

/-- **All characters modulo `q` at `s = 1`**: the logarithmic derivative of the principal table
(of `(s − 1)·L(s, χ₀)`) plus those of the nonprincipal tables, against the root sum of the
concatenated list of all untwisted roots. (`characterSum` is minus the nonprincipal sum.) -/
theorem all_characters_sum_at_one (q J k u m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u))
    (hmk : Γ ⊢[PRAAx] le m (succ k)) (hmu : Γ ⊢[PRAAx] le m u) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (logValue (PrincipalTaylorSplit.source q J (reportStage q J u)) (polePoint J))
        (characterSum q J (succ k) (polePoint J)))
      (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
        (length (append (untwistedRoots q J k) (principalRoots q J u))) (polePoint J))
      (principalCost q J+count q*tableCost q J) (unit m) := by
  have hU := unit_positive (Γ := Γ) m
  have dn := dyadic_weaken _ _ _ m (succ k) hmk (untwisted_sum_at_one q J k hq hk)
  have dp := dyadic_weaken _ _ _ m (reportStage q J u)
    (le_trans hmu (report_stage_late q J u hq)) (principal_log_derivative_at_one q J u hq small)
  exact distance_congr (.eqRefl _)
    ((append_identity _ _).eqTrans (root_sum_append _ _ _).eqSymm) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hU dp dn)

/-- **The root sums at `s = 1`**: the untwisted side (all characters modulo `q`, the principal
table included) and the twisted side. -/
theorem root_sums_at_one (q d J k u m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hkd : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k))
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u))
    (hmk : Γ ⊢[PRAAx] le m (succ k)) (hmu : Γ ⊢[PRAAx] le m u) :
    (Γ ⊢[PRAAx] distanceBounded
      (qsub (logValue (PrincipalTaylorSplit.source q J (reportStage q J u)) (polePoint J))
        (characterSum q J (succ k) (polePoint J)))
      (rootSum (append (untwistedRoots q J k) (principalRoots q J u))
        (length (append (untwistedRoots q J k) (principalRoots q J u))) (polePoint J))
      (principalCost q J+count q*tableCost q J) (unit m)) ∧
    (Γ ⊢[PRAAx] distanceBounded (twistedCharacterSum q d J (succ k) (polePoint J))
      (qnegative (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (polePoint J)))
      (succ (count q)*tableCost (q*d) J) (unit (succ k))) :=
  ⟨all_characters_sum_at_one q J k u m hq hk small hmk hmu,
    twisted_sum_at_one q d J k hq hd ho hc hkd⟩

#print axioms own_log_derivative_at_one
#print axioms principal_log_derivative_at_one
#print axioms root_sums_at_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkRootSums
