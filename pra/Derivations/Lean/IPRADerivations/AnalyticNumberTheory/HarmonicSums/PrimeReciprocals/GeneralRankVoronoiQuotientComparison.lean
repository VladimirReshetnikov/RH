import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankPrescribedQuotientComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiGramCancellation

/-! # General-rank `(r, v)` Voronoi prescribed quotient-by-ceiling Gram comparisons

Instantiates `GeneralRankPrescribedQuotientComparison` on
`OrderProgram.enlarged.classNumber` (and `traceToOrderProgram A c`) paired with
`(N_vor + t_hor + 3)^20`-amplified `NewtonUnitMatrix.charge N_vor t_hor`
(`voronoiRetainedLower`) in arbitrary `PRAModel`s (arity `1`):
1. `OrderProgram.centered_est_of_voronoi_scalar_near_model`.
2. `OrderProgram.under_and_gramCross_of_voronoi_centered_model`.
3. `OrderProgram.under_and_gramCross_of_voronoi_scalar_near_model`.
4. `OrderProgram.balanced_gramCross_of_voronoi_centered_model`.
5. `OrderProgram.balanced_gramCross_of_voronoi_scalar_near_model`.
6. `TraceOrder.under_and_gramCross_of_voronoi_centered_model`.
7. `TraceOrder.balanced_gramCross_of_voronoi_scalar_near_model`.

Placed strictly outside `GRH/` and outside `Analysis/LinearAlgebra/` with zero
`GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation (allowanceGeneral)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison
  (centered_est_of_scalar_near_general gramCrossComparison prescribedQuotient
   prescribedQuotient_nonzero_and_split signedBlockPrice_estimate_of_gramCross
   under_and_gramCross_of_sample_budget under_frame_of_gramCross)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral retainedDiscountGeneral)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.IntOrder (zabs)

variable {D_mod : PRAModel} {pt : D_mod.V}
variable {D_scale r v P_pow S_pow k m R_rank t_steps ell a_level : PTm 1}
variable {K_s V_s E_s c_cnt a_w b_w f_cnt G_unit Q_cost H_jet J_jet l_pen Z_pad : PTm 1}
variable {q_m Z_m H_mesh C_m U_den X_amt Y_amt gp gn E_err e_err T_s W_s w_loss R_slack d_err A_log : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G_grp B L M N_vor e_v t_hor z_H z_U : PTm 1}
variable {principalBody selectionBody lossBody f_H f_U : PTm 2}
variable {f_orders : ZT 2} {lift frame N_col β : ZT 1}
variable {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` + `NewtonUnitMatrix.charge`
-- ============================================================================

theorem OrderProgram.centered_est_of_voronoi_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (hV : le one V_s ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * S_pow * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le (V_s * fact L * Y_amt + V_s * H_mesh * gp)
      (V_s * fact L * X_amt + V_s * H_mesh * gn + e_err) ∈ theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) (V_s * fact L * E_err) ∈ theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (S_pow * c_cnt * m * H_jet) + S_pow * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * S_pow * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_s * D_scale * P_pow * fact L * r) * T_s +
          (V_s * D_scale * P_pow * fact L * r) * w_loss)
        (num 3 * (V_s * D_scale * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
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
  have est_lo :=
    ipra_fact [pos_qZ, hV, scale, ht, hw, hloss, mesh_rev, paid_err, count_eq, balance, room, scalar_lo] =>
      centered_est_of_scalar_near_general pos_qZ hV scale ht hw hloss mesh_rev paid_err
        count_eq balance room scalar_lo
  exact OrderProgram.centered_est_of_voronoi_lower_model
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (G_grp := G_grp)
    ord hN he_v het hG1 hpt_H hpt_U est_lo

theorem OrderProgram.under_and_gramCross_of_voronoi_centered_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    (under (zabs (numeratorOf g)) (denominatorOf g) K_s (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K_s frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s frame) ∈ theory D_mod pt := by
  have hbud := OrderProgram.sample_gram_budget_of_voronoi_centered_model
    ord hD hN he_v het hG1 hr1 h56 pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper lower
  ipra_derive [hB, hBM, hVE, hK, hbud]
  have hpair := under_and_gramCross_of_sample_budget f_orders M (V_s * E_s) B L K_s lift frame
    hB hBM hVE hK hbud
  have hsplit := prescribedQuotient_nonzero_and_split f_orders M (V_s * E_s) lift hVE
  exact .andI hpair.andE₁ (.andI hpair.andE₂ (under_frame_of_gramCross hK hsplit.andE₁ hpair.andE₂))

theorem OrderProgram.under_and_gramCross_of_voronoi_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (hV : le one V_s ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * S_pow * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le (V_s * fact L * Y_amt + V_s * H_mesh * gp)
      (V_s * fact L * X_amt + V_s * H_mesh * gn + e_err) ∈ theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) (V_s * fact L * E_err) ∈ theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (S_pow * c_cnt * m * H_jet) + S_pow * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * S_pow * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let δ₀ := voronoiRetainedLower D_scale r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_s * D_scale * P_pow * fact L * r) * T_s +
          (V_s * D_scale * P_pow * fact L * r) * w_loss)
        (num 3 * (V_s * D_scale * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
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
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    (under (zabs (numeratorOf g)) (denominatorOf g) K_s (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K_s frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s frame) ∈ theory D_mod pt := by
  have est_lo :=
    ipra_fact [pos_qZ, hV, scale, ht, hw, hloss, mesh_rev, paid_err, count_eq, balance, room, scalar_lo] =>
      centered_est_of_scalar_near_general pos_qZ hV scale ht hw hloss mesh_rev paid_err
        count_eq balance room scalar_lo
  exact OrderProgram.under_and_gramCross_of_voronoi_centered_model
    ord hD hB hBM hVE hK hN he_v het hG1 hr1 h56 pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper lower

theorem OrderProgram.balanced_gramCross_of_voronoi_centered_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt := by
  have hbud := OrderProgram.balanced_sample_gram_budget_of_voronoi_centered_model (β := β)
    ord hD hN he_v het hG1 hr1 hP1 hEF pad pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper short_paid
  ipra_derive [hB, hBM, hVE, hK, hEF, hbud]
  have hpair := under_and_gramCross_of_sample_budget f_orders M (V_s * E_s) B L K_s lift
    (signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β) hB hBM hVE hK hbud
  have hsplit := prescribedQuotient_nonzero_and_split f_orders M (V_s * E_s) lift hVE
  have hest := signedBlockPrice_estimate_of_gramCross hK hEF hsplit.andE₁ hpair.andE₂
  exact .andI hpair.andE₂ hest

theorem OrderProgram.balanced_gramCross_of_voronoi_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (hV : le one V_s ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * S_pow * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le (V_s * fact L * Y_amt + V_s * H_mesh * gp)
      (V_s * fact L * X_amt + V_s * H_mesh * gn + e_err) ∈ theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) (V_s * fact L * E_err) ∈ theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (S_pow * c_cnt * m * H_jet) + S_pow * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * S_pow * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let δ₀ := voronoiRetainedLower D_scale r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_s * D_scale * P_pow * fact L * r) * T_s +
          (V_s * D_scale * P_pow * fact L * r) * w_loss)
        (num 3 * (V_s * D_scale * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * r) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * r) * k * J_jet +
        fact L * (num 5 * (P_pow * m * r) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (short_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (m * (c_cnt * H_jet + k * J_jet) + E_s * (num 16 * f_cnt * a_w * fact L)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt := by
  have est_lo :=
    ipra_fact [pos_qZ, hV, scale, ht, hw, hloss, mesh_rev, paid_err, count_eq, balance, room, scalar_lo] =>
      centered_est_of_scalar_near_general pos_qZ hV scale ht hw hloss mesh_rev paid_err
        count_eq balance room scalar_lo
  exact OrderProgram.balanced_gramCross_of_voronoi_centered_model
    ord hD hB hBM hVE hK hN he_v het hG1 hr1 hP1 hEF pad pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper short_paid

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.under_and_gramCross_of_voronoi_centered_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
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
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    (under (zabs (numeratorOf g)) (denominatorOf g) K_s (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K_s frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s frame) ∈ theory D_mod pt :=
  OrderProgram.under_and_gramCross_of_voronoi_centered_model
    (traceToOrderProgram_mem_orderData hidx)
    hD hB hBM hVE hK hN he_v het hG1 hr1 h56 pos unit power count width hell paid_end
    hrows hpt_H hpt_U est_lo upper lower

theorem TraceOrder.balanced_gramCross_of_voronoi_scalar_near_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hD : le one D_scale ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hVE : le one (V_s * E_s) ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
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
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
              (NewtonUnitMatrix.charge N_vor t_hor) G_grp) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (hV : le one V_s ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * S_pow * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le (V_s * fact L * Y_amt + V_s * H_mesh * gp)
      (V_s * fact L * X_amt + V_s * H_mesh * gn + e_err) ∈ theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) (V_s * fact L * E_err) ∈ theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (S_pow * c_cnt * m * H_jet) + S_pow * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (S_pow * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * S_pow * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let δ₀ := voronoiRetainedLower D_scale r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_s * D_scale * P_pow * fact L * r) * T_s +
          (V_s * D_scale * P_pow * fact L * r) * w_loss)
        (num 3 * (V_s * D_scale * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_s D_scale (fact L) P_pow m a_w f_cnt G_unit Q_cost δ₀) ∈
        theory D_mod pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * r) * E_s * G_unit * Q_cost)))
      (ZT.ofNat (V_s * (P_pow * m * r) * k * J_jet +
        fact L * (num 5 * (P_pow * m * r) * V_s * E_s * (f_cnt * b_w) + num 4))) ∈ theory D_mod pt)
    (short_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (m * (c_cnt * H_jet + k * J_jet) + E_s * (num 16 * f_cnt * a_w * fact L)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let g := prescribedQuotient f_orders M (V_s * E_s) lift
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt :=
  OrderProgram.balanced_gramCross_of_voronoi_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hD hB hBM hVE hK hN he_v het hG1 hr1 hP1 hEF pad pos unit power count width hell paid_end
    hrows hpt_H hpt_U pos_qZ hV scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo
    upper short_paid

#print axioms OrderProgram.centered_est_of_voronoi_scalar_near_model
#print axioms OrderProgram.under_and_gramCross_of_voronoi_centered_model
#print axioms OrderProgram.under_and_gramCross_of_voronoi_scalar_near_model
#print axioms OrderProgram.balanced_gramCross_of_voronoi_centered_model
#print axioms OrderProgram.balanced_gramCross_of_voronoi_scalar_near_model
#print axioms TraceOrder.under_and_gramCross_of_voronoi_centered_model
#print axioms TraceOrder.balanced_gramCross_of_voronoi_scalar_near_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
