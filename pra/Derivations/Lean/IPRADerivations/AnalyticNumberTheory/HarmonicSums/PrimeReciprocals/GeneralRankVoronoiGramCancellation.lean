import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankGramPriceCancellation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankClassAndVoronoiPrimeBudget

/-! # General-rank `(r, v)` Gram-lift-prime cancellation with Voronoi and class-number discounts

Combines `GeneralRankGramPriceCancellation` and `GeneralRankClassAndVoronoiPrimeBudget`
in arbitrary `PRAModel`s (arity `1`):
1. `voronoiRetainedLower`: explicit lower bound on `retainedDiscountGeneral` carrying
   `OrderProgram.enlarged.classNumber` and the `(N_vor + t_hor + 3)^20`-amplified Voronoi term.
2. `OrderProgram.allowanceGeneral_voronoi_lower_of_model` and
   `OrderProgram.centered_est_of_voronoi_lower_model`.
3. `OrderProgram.net_gram_comparison_of_voronoi_centered_model`.
4. `OrderProgram.sample_gram_budget_of_voronoi_centered_model` and
   `OrderProgram.balanced_sample_gram_budget_of_voronoi_centered_model`.
5. `TraceOrder.sample_gram_budget_of_voronoi_centered_model` and
   `TraceOrder.balanced_sample_gram_budget_of_voronoi_centered_model`.

Placed strictly outside `GRH/` and outside `Analysis/LinearAlgebra/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation
  (allowanceGeneral allowanceGeneral_mono_delta compare_general
   frame_lower_of_signedBlockPrice_balanced sample_gram_budget_of_centered_general)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral netOrderBudgetGeneral
   retainedDiscountGeneral)
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds (harmonicExponentSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (primeSignedPrices)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)

/-- Explicit retained discount lower bound carrying enlarged class-number exponents and
`(N_vor + t_hor + 3)^20`-amplified Voronoi term exponents. -/
def voronoiRetainedLower
    (D_scale r v P_pow k R_rank t_steps ell a_level : PTm 1)
    (c₁ c₂ c₄ B L M N_vor t_hor z_H z_U : PTm 1)
    (lossBody f_H f_U : PTm 2) : PTm 1 :=
  D_scale * (v * R_rank *
      ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
       c₂ * pw (N_vor + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
    P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
  k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)

variable {D_mod : PRAModel} {pt : D_mod.V}
variable {D_scale r v P_pow S_pow k m R_rank t_steps ell a_level : PTm 1}
variable {K_s V_s E_s c_cnt a_w b_w f_cnt G_unit Q_cost H_jet J_jet l_pen Z_pad : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G_grp B L M N_vor e_v t_hor z_H z_U : PTm 1}
variable {principalBody selectionBody lossBody f_H f_U : PTm 2}
variable {f_orders : ZT 2} {lift frame N_col β : ZT 1}
variable {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` + `NewtonUnitMatrix.charge`
-- ============================================================================

theorem OrderProgram.allowanceGeneral_voronoi_lower_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt) :
    le (allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost
          (voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
            c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U))
       (allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost
          (retainedDiscountGeneral D_scale r v P_pow k R_rank t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp)
            lossBody (column B L) M)) ∈ theory D_mod pt := by
  have hlo := OrderProgram.retainedDiscount_voronoi_lower_of_model
    (D_scale := D_scale) (r := r) (v := v) (P_pow := P_pow) (k := k) (R := R_rank)
    (t_steps := t_steps) (ell := ell) (a_level := a_level)
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (L := L) (lossBody := lossBody)
    ord hN he_v het hG1 hpt_H hpt_U
  exact ipra_fact [hlo] => allowanceGeneral_mono_delta hlo

theorem OrderProgram.centered_est_of_voronoi_lower_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt) :
    let X := ap2 (sumF (principalBody * column B L)) M (var 0)
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let δ := retainedDiscountGeneral D_scale r v P_pow k R_rank t_steps ell a_level
      charge lossBody (column B L) M
    le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
      (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
        E_s * S_pow * fact L *
          allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ) ∈
      theory D_mod pt := by
  have hall := OrderProgram.allowanceGeneral_voronoi_lower_of_model
    (r := r) (v := v) (K_s := K_s) (V_s := V_s) (D_scale := D_scale) (L := L)
    (P_pow := P_pow) (m := m) (a_w := a_w) (f_cnt := f_cnt) (G_unit := G_unit) (Q_cost := Q_cost)
    (k := k) (R_rank := R_rank) (t_steps := t_steps) (ell := ell) (a_level := a_level)
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (lossBody := lossBody)
    ord hN he_v het hG1 hpt_H hpt_U
  exact ipra_fact [est_lo, hall] => by
    ipra_le sl est_lo + 𝔞 (E_s * S_pow * fact L) * sl hall

theorem OrderProgram.net_gram_comparison_of_voronoi_centered_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one (V_s * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * S_pow) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * v) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * v) * k * J_jet +
        fact L * (num 5 * (P_pow * m * v) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (lower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (frame - ZT.ofNat one)) ∈ theory D_mod pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    zle (ZT.ofNat K_s *
          (ZT.ofNat (V_s * E_s) *
              netOrderBudgetGeneral D_scale r v P_pow k m R_rank t_steps ell a_level
                principalBody charge lossBody B L M +
            ZT.ofNat (D_scale * fact L) * (lift + ZT.ofNat one)))
        (ZT.ofNat (D_scale * (fact L * (V_s * E_s))) * (frame - ZT.ofNat one)) ∈ theory D_mod pt := by
  have hest := OrderProgram.centered_est_of_voronoi_lower_model
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (G_grp := G_grp)
    ord hN he_v het hG1 hpt_H hpt_U est_lo
  exact ipra_fact [hr1, h56, pos, unit, power, count, width, hest, upper, lower] =>
    compare_general lift frame hr1 h56 pos unit power count width hest upper lower

theorem OrderProgram.sample_gram_budget_of_voronoi_centered_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one (V_s * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * S_pow) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral D_scale r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P_pow k R_rank t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * v) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * v) * k * J_jet +
        fact L * (num 5 * (P_pow * m * v) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (lower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (frame - ZT.ofNat one)) ∈ theory D_mod pt) :
    zle (ZT.ofNat K_s * (ZT.ofNat (V_s * E_s) * (primeSignedPrices f_orders B L).sum M (var 0) +
          ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * (V_s * E_s)) * (frame - ZT.ofNat one)) ∈ theory D_mod pt := by
  have hest := OrderProgram.centered_est_of_voronoi_lower_model
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (G_grp := G_grp)
    ord hN he_v het hG1 hpt_H hpt_U est_lo
  exact sample_gram_budget_of_centered_general f_orders
    r v K_s V_s D_scale P_pow S_pow E_s k c_cnt m a_w b_w f_cnt G_unit Q_cost H_jet J_jet l_pen
    R_rank t_steps ell a_level B L M principalBody selectionBody
    (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp)
    lossBody lift frame hD hr1 h56 pos unit power count width hell paid_end hrows hest upper lower

theorem OrderProgram.balanced_sample_gram_budget_of_voronoi_centered_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hP1 : le one P_pow ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one (V_s * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * S_pow) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral D_scale r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r r P_pow k R_rank t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r r K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * r) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * r) * k * J_jet +
        fact L * (num 5 * (P_pow * m * r) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (short_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (m * (c_cnt * H_jet + k * J_jet) + E_s * (num 16 * f_cnt * a_w * fact L)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    zle (ZT.ofNat K_s * (ZT.ofNat (V_s * E_s) * (primeSignedPrices f_orders B L).sum M (var 0) +
          ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * (V_s * E_s)) *
        (signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β - ZT.ofNat one)) ∈
      theory D_mod pt := by
  have h56 : le (num 5 * r) (num 6 * r) ∈ theory D_mod pt := ipra_fact [hr1] => by ipra_le!
  have hlo : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + r * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) *
        (signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β - ZT.ofNat one)) ∈
      theory D_mod pt :=
    ipra_fact [hP1, hr1, hEF, pad, short_paid] =>
      frame_lower_of_signedBlockPrice_balanced hP1 hr1 (.eqRefl r) hEF pad short_paid
  exact OrderProgram.sample_gram_budget_of_voronoi_centered_model
    ord hD hN he_v het hG1 hr1 h56 pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper hlo

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.sample_gram_budget_of_voronoi_centered_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hD : le one D_scale ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one (V_s * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * S_pow) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral D_scale r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P_pow k R_rank t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
              (traceToOrderProgram A c).enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * v) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * v) * k * J_jet +
        fact L * (num 5 * (P_pow * m * v) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (lower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (frame - ZT.ofNat one)) ∈ theory D_mod pt) :
    zle (ZT.ofNat K_s * (ZT.ofNat (V_s * E_s) * (primeSignedPrices f_orders B L).sum M (var 0) +
          ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * (V_s * E_s)) * (frame - ZT.ofNat one)) ∈ theory D_mod pt :=
  OrderProgram.sample_gram_budget_of_voronoi_centered_model
    (traceToOrderProgram_mem_orderData hidx)
    hD hN he_v het hG1 hr1 h56 pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper lower

theorem TraceOrder.balanced_sample_gram_budget_of_voronoi_centered_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hD : le one D_scale ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hP1 : le one P_pow ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one (V_s * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * S_pow) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral D_scale r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r r P_pow k R_rank t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
              (traceToOrderProgram A c).enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (est_lo :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let δ₀ := voronoiRetainedLower D_scale r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (K_s * (V_s * D_scale * P_pow * fact L * r) * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X))
        (K_s * (V_s * D_scale * P_pow * fact L * r) * S_pow * c_cnt * (m * H_jet + num 4 * E_s * a_w * fact L) +
          E_s * S_pow * fact L *
            allowanceGeneral r r K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * r) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * r) * k * J_jet +
        fact L * (num 5 * (P_pow * m * r) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (short_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (m * (c_cnt * H_jet + k * J_jet) + E_s * (num 16 * f_cnt * a_w * fact L)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    zle (ZT.ofNat K_s * (ZT.ofNat (V_s * E_s) * (primeSignedPrices f_orders B L).sum M (var 0) +
          ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * (V_s * E_s)) *
        (signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β - ZT.ofNat one)) ∈
      theory D_mod pt :=
  OrderProgram.balanced_sample_gram_budget_of_voronoi_centered_model
    (traceToOrderProgram_mem_orderData hidx)
    hD hN he_v het hG1 hr1 hP1 hEF pad pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper short_paid

#print axioms OrderProgram.allowanceGeneral_voronoi_lower_of_model
#print axioms OrderProgram.centered_est_of_voronoi_lower_model
#print axioms OrderProgram.net_gram_comparison_of_voronoi_centered_model
#print axioms OrderProgram.sample_gram_budget_of_voronoi_centered_model
#print axioms OrderProgram.balanced_sample_gram_budget_of_voronoi_centered_model
#print axioms TraceOrder.sample_gram_budget_of_voronoi_centered_model
#print axioms TraceOrder.balanced_sample_gram_budget_of_voronoi_centered_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
