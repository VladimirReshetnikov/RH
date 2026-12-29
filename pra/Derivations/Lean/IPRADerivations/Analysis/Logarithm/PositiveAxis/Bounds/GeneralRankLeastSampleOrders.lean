import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.GeneralRankHalfThresholdComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DirectJetAndFrameColumnBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SampledWitnessQuotientComparison
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedMinimum

/-! # General-rank `(r, v)` `leastRow` sampled prime orders and all-prime local tests

Extracts and generalizes `OrdinaryQuerySampleOrders`, `OrdinaryQuerySampleProduct`,
`OrdinaryQueryProductSamples.sampled_of_product`, `OrdinaryQueryLevelCredit`,
`OrdinaryQueryUnitCredit`, `OrdinaryQueryOrderBound`, and `OrdinaryQueryOrderSums`
from `(1, 1)` to arbitrary `(r, v)` (`1 ≤ r`, `r ≤ v`, `5 * v ≤ 6 * r`) strictly
outside `GRH/` with zero `GRH/` imports:
1. `leastSampleOrders` and `leastSampleOrders_at`.
2. `localSampleTest`, `prescribed_localSampleTest_{below,minimal,above,all}`,
   and `localSampleTest_of_product_split`.
3. `leastSampleOrders_row_bound_general` and `leastSampleOrders_total_bound_general`.
4. `leastSampleQuotient_all_primes_and_gramCross_of_scalar_near` delivering both
   all-prime local valuation tests and the sampled-quotient Gram cross comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow subst_leastRow)
open LeanProofs.IPRA.IntOrder (zabs)
open CompensatedLiftAndSampledWitness (diagramPrice sampledCost sampledWitness)
open GeneralRankGramPriceCancellation (allowanceGeneral)
open GeneralRankPrescribedQuotientComparison (gramCrossComparison)
open GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral orderTotalGeneral
   order_row_bound_of_index_general order_total_bound_general retainedDiscountGeneral)
open GradedExponential
  (discounted_leastRow_comparison_general halfThreshold selected_leastRow_comparison_general)
open Products (fact)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (under)
open RationalPrimeValuation
  (congr_value nonzero nonzero_left nonzero_right one_value prescribed prescribed_fits
   prescribed_minimal prescribed_nonzero prescribed_outside val_prime_power value value_multiply)
open RationalSupMetric (denominatorOf numeratorOf)
open SampledWitnessQuotientComparison
  (sampledQuotient sampledQuotient_split_cost_and_gramCross_of_scalar_near)

variable {Γ : List (Fm PTm 1)}

-- ============================================================================
-- Section 1: General-rank `leastSampleOrders` program
-- ============================================================================

/-- Arity-2 `leastRow` program computing the least admissible signed prime order at
general rank and dimension `(r, v)`. -/
def leastSampleOrders
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2) : ZT 2 :=
  let p : PTm 2 := var 0
  let h := e * L_lifts * P_pow
  let X := ZT.ofNat two * (ZT.ofNat (Syn.shift (h * r)) * thresholdBody) -
    ZT.ofNat two * ZT.ofNat (Syn.shift (e * L_lifts) * indexBody)
  let A := ZT.ofNat (Syn.shift (v * R_rank)) *
      ZT.ofNat (val p (pw p (Syn.shift e * chargeRow))) +
    ZT.ofNat (Syn.shift (v * k * (e * L_lifts * k))) * unitBody
  let E := ZT.ofNat (Syn.shift (h * errCopies * errExp) * val p (Syn.shift errOrder))
  leastRow (pw two p) (Syn.shift (L_lifts * P_pow)) X
    (ZT.ofNat (Syn.shift L_lifts) * A) E (ZT.ofNat (Syn.shift (h * errRem)))

theorem leastSampleOrders_at
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2) :
    let h := e * L_lifts * P_pow
    let X := ZT.ofNat two * (ZT.ofNat (h * r) * thresholdBody.subst ![p, var 0]) -
      ZT.ofNat two * ZT.ofNat (e * L_lifts * inst2 indexBody p (var 0))
    let A := ZT.ofNat (v * R_rank) *
        ZT.ofNat (val p (pw p (e * inst2 chargeRow p (var 0)))) +
      ZT.ofNat (v * k * (e * L_lifts * k)) * unitBody.subst ![p, var 0]
    let E := ZT.ofNat (h * errCopies * errExp * val p errOrder)
    (leastSampleOrders r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow).subst ![p, var 0] =
      leastRow (pw two p) (L_lifts * P_pow) X
        (ZT.ofNat L_lifts * A) E (ZT.ofNat (h * errRem)) := by
  simp only [leastSampleOrders, subst_leastRow, ZT.subst_add, ZT.subst_sub, ZT.subst_mul,
    ZT.subst_ofNat, ↓AnalyticNumberTheory.Valuation.subst_val, PTm.subst_mul, pw, subst_ap2,
    subst_shift_unary, Syn.subst_var, Matrix.cons_val_zero, two, one, PTm.subst_succ,
    PTm.subst_zero, inst2]

-- ============================================================================
-- Section 2: All-prime local valuation tests and split invariance
-- ============================================================================

/-- Cleared local prime valuation inequality for a factor pair `(g, y)` at prime `p`. -/
def localSampleTest
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (g y p : PTm 1) : Fm PTm 1 :=
  let h := e * L_lifts * P_pow
  let X := ZT.ofNat two * (ZT.ofNat (h * r) * thresholdBody.subst ![p, var 0]) -
    ZT.ofNat two * ZT.ofNat (e * L_lifts * inst2 indexBody p (var 0))
  let A := ZT.ofNat (v * R_rank) *
      ZT.ofNat (val p (pw p (e * inst2 chargeRow p (var 0)))) +
    ZT.ofNat (v * k * (e * L_lifts * k)) * unitBody.subst ![p, var 0]
  let E := ZT.ofNat (h * errCopies * errExp * val p errOrder)
  zle (ZT.ofNat (pw two p) *
      (X - ZT.ofNat (L_lifts * P_pow) * (value p g + value p y) - ZT.ofNat L_lifts * A - E))
    (ZT.ofNat (h * errRem))

theorem prescribed_localSampleTest_below
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem N p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (hLP : Γ ⊢[PRAAx] le one (L_lifts * P_pow)) :
    let f_ord := leastSampleOrders r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow (prescribed f_ord (var 0) N) scalarOne p :=
  prescribed_fits _ (var 0) N hp hi (pw_one_le Common.one_le_two p) hLP
    (leastSampleOrders_at r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem p
      thresholdBody unitBody indexBody chargeRow)

theorem prescribed_localSampleTest_minimal
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem N g y p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (hLP : Γ ⊢[PRAAx] le one (L_lifts * P_pow))
    (paid : Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow g y p) :
    let f_ord := leastSampleOrders r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    Γ ⊢[PRAAx] zle (value p (prescribed f_ord (var 0) N)) (value p g + value p y) :=
  prescribed_minimal _ (var 0) N hp hi (pw_one_le Common.one_le_two p) hLP
    (leastSampleOrders_at r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem p
      thresholdBody unitBody indexBody chargeRow) paid

theorem prescribed_localSampleTest_above
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem N p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hlate : Γ ⊢[PRAAx] le N p)
    (hoff_T : Γ ⊢[PRAAx] zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero))
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) :
    let f_ord := leastSampleOrders r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow (prescribed f_ord (var 0) N) scalarOne p := by
  intro f_ord
  have hQ0 := prescribed_outside f_ord (var 0) N hp hlate
  have h1 := (one_value p hp).andE₂
  unfold localSampleTest
  ipra_zle
    𝔞 (pw two p * (two * (e * L_lifts * P_pow * r))) * zsl hoff_T +
    𝔞 (pw two p * (L_lifts * (v * k * (e * L_lifts * k)))) * zsl hU +
    𝔞 (pw two p * (two * (e * L_lifts * inst2 indexBody p (var 0)) +
      L_lifts * (v * R_rank * val p (pw p (e * inst2 chargeRow p (var 0)))) +
      e * L_lifts * P_pow * errCopies * errExp * val p errOrder)) +
    𝔞 (e * L_lifts * P_pow * errRem)
    with 𝔞 (pw two p * (L_lifts * P_pow)) * (ZT.toZ_eq hQ0 + ZT.toZ_eq h1)

theorem prescribed_localSampleTest_all
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem N p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hLP : Γ ⊢[PRAAx] le one (L_lifts * P_pow))
    (hoff_above : Γ ⊢[PRAAx] le N p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero))
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) :
    let f_ord := leastSampleOrders r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow (prescribed f_ord (var 0) N) scalarOne p := by
  refine .orE (lt_or_le p N) ?_ ?_
  · exact prescribed_localSampleTest_below r v e L_lifts P_pow k R_rank errCopies errExp errOrder
      errRem N p thresholdBody unitBody indexBody chargeRow hp.wk Prf.hyp0 hLP.wk
  · exact prescribed_localSampleTest_above r v e L_lifts P_pow k R_rank errCopies errExp errOrder
      errRem N p thresholdBody unitBody indexBody chargeRow hp.wk Prf.hyp0
      (hoff_above.wk.impE Prf.hyp0) hU.wk

theorem localSampleTest_of_product_split
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem Q g y p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hQ : Γ ⊢[PRAAx] nonzero Q)
    (heq : Γ ⊢[PRAAx] rationalEq (multiply g y) Q)
    (h : Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow Q scalarOne p) :
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow g y p := by
  have prod := congr_value p (multiply g y) Q hp hQ heq
  have pair := value_multiply p g y hp (nonzero_left prod.andE₁) (nonzero_right prod.andE₁)
  have h1 := (one_value p hp).andE₂
  unfold localSampleTest at h ⊢
  refine IntOrder.zle_congr ?_ rfl h
  simp only [ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat]
  rw [ZT.toZ_eq h1, ← ZT.toZ_eq prod.andE₂, ZT.toZ_eq pair.andE₂, ZT.toZ_add]
  simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.add_zero]

-- ============================================================================
-- Section 3: Automatic per-prime `hrows` and `orderTotalGeneral` bound
-- ============================================================================

/-- Per-prime signed row bound for `leastSampleOrders` at `e := P_pow` and arbitrary
`(r, v)` with `r ≤ v`, combining `discounted_leastRow_comparison_general`,
`selected_leastRow_comparison_general`, and `order_row_bound_of_index_general`. -/
theorem leastSampleOrders_row_bound_general
    (r v L_lifts H_sq F_far P_pow k R_rank t_steps ell a_level G_p p : PTm 1)
    (errCopies errExp errOrder errRem : PTm 1)
    (thresholdBody unitBody : ZT 2)
    (principalBody selectionBody indexBody chargeRow lossBody : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] le one L_lifts) (hH : Γ ⊢[PRAAx] le one H_sq)
    (hF : Γ ⊢[PRAAx] le one F_far) (hP : Γ ⊢[PRAAx] le one P_pow)
    (hrv : Γ ⊢[PRAAx] le r v) (power : Γ ⊢[PRAAx] P_pow ≐ k * F_far)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (unitBody.subst ![p, var 0]))
    (hindex : Γ ⊢[PRAAx] le (num 9 * k * t_steps * inst2 lossBody p (var 0))
      (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0))))
    (hbit : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ zero ⋎
      inst2 selectionBody p (var 0) ≐ one)
    (hoff_loss : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ zero ⟶
      inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level))
    (hoff_T : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ zero ⟶
      ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level)))
    (hon_J : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ one ⟶
      eqb p ell * a_level ≐ zero)
    (hon_split : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ one ⟶
      ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
        ZT.ofNat k * unitBody.subst ![p, var 0]))
    (hon_T : Γ ⊢[PRAAx] inst2 selectionBody p (var 0) ≐ one ⟶
      ZT.eq (thresholdBody.subst ![p, var 0])
        (ZT.ofNat L_lifts * halfThreshold L_lifts H_sq F_far G_p (inst2 lossBody p (var 0)))) :
    let f_ord := leastSampleOrders r v P_pow L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (two * H_sq) * f_ord.subst ![p, var 0] +
        ZT.ofNat (inst2 (discountRowGeneral (two * H_sq) r v P_pow k R_rank t_steps ell a_level
          chargeRow lossBody) p (var 0)))
      (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_sq) r P_pow k L_lifts
        principalBody selectionBody) p (var 0))) := by
  intro f_ord
  have hval := val_prime_power p (P_pow * inst2 chargeRow p (var 0)) hp
  have hD : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  apply order_row_bound_of_index_general hindex
  dsimp only [f_ord]
  rw [leastSampleOrders_at]
  refine .orE hbit ?_ ?_
  · have hoff : ((inst2 selectionBody p (var 0) ≐ zero) :: Γ) ⊢[PRAAx]
        inst2 selectionBody p (var 0) ≐ zero := Prf.hyp0
    exact discounted_leastRow_comparison_general r v P_pow k (inst2 indexBody p (var 0))
      (P_pow * L_lifts * P_pow * errCopies * errExp * val p errOrder)
      (P_pow * L_lifts * P_pow * errRem)
      (inst2 principalBody p (var 0)) (inst2 lossBody p (var 0))
      (inst2 chargeRow p (var 0)) (eqb p ell * a_level) R_rank
      (val p (pw p (P_pow * inst2 chargeRow p (var 0))))
      (inst2 selectionBody p (var 0))
      hL.wk hP.wk hD.wk hU.wk power.wk
      (hoff_loss.wk.impE hoff) (hoff_T.wk.impE hoff) hval.wk
  · have hon : ((inst2 selectionBody p (var 0) ≐ one) :: Γ) ⊢[PRAAx]
        inst2 selectionBody p (var 0) ≐ one := Prf.hyp0
    exact selected_leastRow_comparison_general k (inst2 indexBody p (var 0))
      (P_pow * L_lifts * P_pow * errCopies * errExp * val p errOrder)
      (P_pow * L_lifts * P_pow * errRem)
      R_rank (inst2 chargeRow p (var 0)) (eqb p ell * a_level)
      (inst2 lossBody p (var 0)) (inst2 selectionBody p (var 0))
      hL.wk hH.wk hF.wk hD.wk hP.wk hrv.wk hU.wk power.wk hval.wk
      hon (hon_J.wk.impE hon) (hon_split.wk.impE hon) (hon_T.wk.impE hon)

/-- `PRAModel` total prime-sum order bound for `leastSampleOrders` at `e := P_pow`. -/
theorem leastSampleOrders_total_bound_general {M : PRAModel} {pt : M.V}
    (r v m H_sq F_far P_pow k R_rank t_steps ell a_level B L N : PTm 1)
    (errCopies errExp errOrder errRem : PTm 1)
    (thresholdBody unitBody : ZT 2)
    (principalBody selectionBody indexBody chargeRow lossBody : PTm 2)
    (hL : le one m ∈ theory M pt) (hH : le one H_sq ∈ theory M pt)
    (hF : le one F_far ∈ theory M pt) (hP : le one P_pow ∈ theory M pt)
    (hrv : le r v ∈ theory M pt) (power : (P_pow ≐ k * F_far) ∈ theory M pt)
    (hrows_data : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory M pt ∧
      (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
        (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory M pt ∧
      (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
        inst2 selectionBody p (var 0) ≐ one) ∈ theory M pt ∧
      (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
        inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory M pt ∧
      (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
        ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory M pt ∧
      (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
        eqb p ell * a_level ≐ zero) ∈ theory M pt) :
    (∀ p : PTm 1, lt p N ∈ theory M pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory M pt) →
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    zle (ZT.ofNat (two * H_sq) * (RationalLogarithmRate.primeSignedPrices f_ord B L).sum N (var 0))
      (orderTotalGeneral (two * H_sq) r v P_pow k m R_rank t_steps ell a_level
        principalBody selectionBody chargeRow lossBody B L N) ∈ theory M pt := by
  intro hG f_ord
  refine order_total_bound_general f_ord (two * H_sq) r v P_pow k m R_rank t_steps ell a_level
    principalBody selectionBody chargeRow lossBody B L N ?_
  intro p hp
  obtain ⟨hU, hidx, hbit, hoff_loss, hoff_T, hon_J⟩ := hrows_data p hp
  obtain ⟨G_p, hon_split, hon_T⟩ := hG p hp
  ipra_derive [hL, hH, hF, hP, hrv, power, hU, hidx, hbit, hoff_loss, hoff_T, hon_J, hon_split, hon_T]
  exact .impI (leastSampleOrders_row_bound_general r v m H_sq F_far P_pow k R_rank t_steps
    ell a_level G_p p errCopies errExp errOrder errRem thresholdBody unitBody
    principalBody selectionBody indexBody chargeRow lossBody Prf.hyp0
    hL.wk hH.wk hF.wk hP.wk hrv.wk power.wk
    (hU.wk.impE Prf.hyp0) (hidx.wk.impE Prf.hyp0) (hbit.wk.impE Prf.hyp0)
    (hoff_loss.wk.impE Prf.hyp0) (hoff_T.wk.impE Prf.hyp0) (hon_J.wk.impE Prf.hyp0)
    (hon_split.wk.impE Prf.hyp0) (hon_T.wk.impE Prf.hyp0))

/-- End-to-end `PRAModel` synthesis theorem for `leastSampleOrders` (`D := 2 * H_sq`,
`e := P_pow`): discharges `hrows`, `lift`, `upper`, and `est` automatically, and proves
BOTH the sampled-quotient Gram cross comparison AND `localSampleTest` at every prime `p`. -/
theorem leastSampleQuotient_all_primes_and_gramCross_of_scalar_near {M : PRAModel} {pt : M.V}
    (r v K H_sq P_pow F_far E k c m a b f G Q R_src H J l R_rank t_steps ell a_level B L N : PTm 1)
    (U_jet V_jet M_jet S_wt cp cn r_prec : PTm 1)
    (errCopies errExp errOrder errRem : PTm 1)
    (q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack d A_log : PTm 1)
    (thresholdBody unitBody : ZT 2)
    (principalBody selectionBody indexBody chargeRow lossBody : PTm 2)
    (c_center frame : ZT 1)
    (hB : le one B ∈ theory M pt) (hBL : le (B * N) L ∈ theory M pt)
    (hE : le one E ∈ theory M pt) (hG : le one G ∈ theory M pt)
    (hR : le one R_src ∈ theory M pt) (hK : le one K ∈ theory M pt)
    (hU_jet : le one U_jet ∈ theory M pt) (hV_jet : le one V_jet ∈ theory M pt)
    (hH_sq : le one H_sq ∈ theory M pt) (hF_far : le one F_far ∈ theory M pt)
    (hP_pow : le one P_pow ∈ theory M pt) (hm1 : le one m ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (hrv : le r v ∈ theory M pt)
    (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P_pow * fact L) ∈ theory M pt)
    (unit : le one ((G * (num 64 * R_src)) * P_pow * E * f * a) ∈ theory M pt)
    (power : (P_pow ≐ k * F_far) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (hr_prec : le one r_prec ∈ theory M pt) (hkr : le k r_prec ∈ theory M pt)
    (hmesh_jet : le r_prec M_jet ∈ theory M pt) (hsize_jet : le S_wt (f * b) ∈ theory M pt)
    (hcnt_jet : le f (f * b) ∈ theory M pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G)) ∈ theory M pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J E S_wt f zero zero zero cp cn) ∈ theory M pt)
    (paid_end : endpointsPaidGeneral (two * H_sq) r P_pow k m principalBody selectionBody lossBody B L N ∈
      theory M pt)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory M pt)
    (hoff_above : ∀ p : PTm 1, prime p ∈ theory M pt →
      (le N p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory M pt)
    (hrows_spec : ∀ p : PTm 1, lt p N ∈ theory M pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
          (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
          inst2 selectionBody p (var 0) ≐ one) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          eqb p ell * a_level ≐ zero) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory M pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory M pt)
    (pos_qZ : le one (q * Z) ∈ theory M pt)
    (scale : (K * b ≐ H_mesh * (q * Z) * F_far * C * U_den) ∈ theory M pt)
    (ht : (T ≐ C * (m * U_den) * X_amt) ∈ theory M pt)
    (hw : (W ≐ C * (m * U_den) * Y_amt) ∈ theory M pt)
    (hloss : (w ≐ C * E_err) ∈ theory M pt)
    (mesh_rev : le ((G * (num 64 * R_src)) * fact L * Y_amt + (G * (num 64 * R_src)) * H_mesh * gp)
      ((G * (num 64 * R_src)) * fact L * X_amt + (G * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
      theory M pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) ((G * (num 64 * R_src)) * fact L * E_err) ∈
      theory M pt)
    (count_eq : (f ≐ c * q) ∈ theory M pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      (q * Z * (F_far * c * m * H) + F_far * Z * R_slack + E * m * b * gp ≐
        q * Z * (F_far * c * E * a * l + E * m * X) + E * m * b * gn +
          E * F_far * a * Z * (m * d + num 32 * f * A_log)) ∈ theory M pt)
    (room : le R_slack (f * E * a * (num 4 * fact L + num 32 * A_log)) ∈ theory M pt)
    (scalar :
      let V_coeff := G * (num 64 * R_src)
      let δ := retainedDiscountGeneral (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W +
          num 3 * allowanceGeneral r v K V_coeff (two * H_sq) (fact L) P_pow m a f G Q δ) ∈
        theory M pt)
    (lower : zle
      (ZT.ofNat (P_pow * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow
    let y := sampledWitness U_jet V_jet E S_wt G k (P_pow * m * v) Q R_src c_center
    let g := sampledQuotient f_ord N U_jet V_jet E S_wt G k (P_pow * m * v) Q R_src c_center
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) N) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E S_wt G k (P_pow * m * v) Q R_src c_center ⋏
      gramCrossComparison g K frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K frame) ∈ theory M pt ∧
    (∀ p : PTm 1, prime p ∈ theory M pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody chargeRow g y p ∈ theory M pt) := by
  intro f_ord y g
  have hD : le one (two * H_sq) ∈ theory M pt := by
    ipra_derive [hH_sq]
    exact Common.one_le_two_mul _ hH_sq
  have hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat (two * H_sq) * f_ord.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral (two * H_sq) r v P_pow k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_sq) r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt := by
    intro p hp
    obtain ⟨G_p, hidx, hbit, hoff_loss, hoff_T, hon_J, hon_split, hon_T⟩ := hrows_spec p hp
    have hUp := hU_all p
    ipra_derive [hm1, hH_sq, hF_far, hP_pow, hrv, power, hUp, hidx, hbit, hoff_loss, hoff_T,
      hon_J, hon_split, hon_T]
    exact .impI (leastSampleOrders_row_bound_general r v m H_sq F_far P_pow k R_rank t_steps
      ell a_level G_p p errCopies errExp errOrder errRem thresholdBody unitBody
      principalBody selectionBody indexBody chargeRow lossBody Prf.hyp0
      hm1.wk hH_sq.wk hF_far.wk hP_pow.wk hrv.wk power.wk
      (hUp.wk.impE Prf.hyp0) (hidx.wk.impE Prf.hyp0) (hbit.wk.impE Prf.hyp0)
      (hoff_loss.wk.impE Prf.hyp0) (hoff_T.wk.impE Prf.hyp0) (hon_J.wk.impE Prf.hyp0)
      (hon_split.wk.impE Prf.hyp0) (hon_T.wk.impE Prf.hyp0))
  have hmain := sampledQuotient_split_cost_and_gramCross_of_scalar_near f_ord
    r v K (two * H_sq) P_pow F_far E k c m a b f G Q R_src H J l R_rank t_steps ell a_level B L N
    U_jet V_jet M_jet S_wt cp cn r_prec
    q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack d A_log
    principalBody selectionBody chargeRow lossBody c_center frame
    hD hB hBL hE hG hR hK hU_jet hV_jet hr1 h56 pos unit power count width hell
    hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct paid_end hrows
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar lower
  refine ⟨hmain, ?_⟩
  intro p hp
  have hU_p := hU_all p
  have hoff_p := hoff_above p hp
  ipra_derive [hp, hm1, hP_pow, hU_p, hoff_p, hmain]
  have hQ_all := prescribed_localSampleTest_all r v P_pow m P_pow k R_rank errCopies errExp
    errOrder errRem N p thresholdBody unitBody indexBody chargeRow hp
    (Common.one_le_mul _ _ hm1 hP_pow) hoff_p (hU_p.impE hp)
  exact localSampleTest_of_product_split r v P_pow m P_pow k R_rank errCopies errExp
    errOrder errRem (prescribed f_ord (var 0) N) g y p thresholdBody unitBody indexBody chargeRow
    hp (prescribed_nonzero f_ord (var 0) N) hmain.andE₂.andE₂.andE₁ hQ_all

#print axioms leastSampleOrders_at
#print axioms prescribed_localSampleTest_below
#print axioms prescribed_localSampleTest_minimal
#print axioms prescribed_localSampleTest_above
#print axioms prescribed_localSampleTest_all
#print axioms localSampleTest_of_product_split
#print axioms leastSampleOrders_row_bound_general
#print axioms leastSampleOrders_total_bound_general
#print axioms leastSampleQuotient_all_primes_and_gramCross_of_scalar_near

end LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
