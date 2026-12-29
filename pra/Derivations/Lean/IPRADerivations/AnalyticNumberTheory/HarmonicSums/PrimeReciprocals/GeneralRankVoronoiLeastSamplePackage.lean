import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DirectJetAndFrameColumnBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankLeastSampleOrders
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiSampledQuotient

/-! # End-to-end general-rank `(r, v)` Voronoi least-sample witness packages

Instantiates `DirectJetAndFrameColumnBounds` and `GeneralRankLeastSampleOrders` on
`OrderProgram.enlarged.classNumber` (and `traceToOrderProgram A c`) paired with
`(N_vor + t_hor + 3)^20`-amplified `NewtonUnitMatrix.charge N_vor t_hor`
(`voronoiRetainedLower`) in arbitrary `PRAModel`s (arity `1`):
1. `OrderProgram.leastSampleOrders_voronoi_row_bound`
2. `OrderProgram.leastSampleQuotient_voronoi_package_of_scalar_near_model`
3. `OrderProgram.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model`
4. `TraceOrder.leastSampleQuotient_voronoi_package_of_scalar_near_model`
5. `TraceOrder.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model`

Automatically discharges `hrows`, `lift`, `upper`, `est`, and (in the balanced
packages via `frame_column_monotone`) `lower` / `short_paid`, strictly outside
`GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness
  (diagramPrice sampledCost sampledWitness)
open LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds
  (frame_column_monotone sourceAllowance20)
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation (allowanceGeneral)
open LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
  (leastSampleOrders leastSampleOrders_row_bound_general localSampleTest
   localSampleTest_of_product_split prescribed_localSampleTest_all)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison (gramCrossComparison)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero prescribed prescribed_nonzero)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison (sampledQuotient)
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
variable {r v H_sq P_pow F_far k m R_rank t_steps ell a_level : PTm 1}
variable {K_s E_s c_cnt a_w b_w f_cnt G_s Q_cost R_src H_jet J_jet l_pen Z_pad : PTm 1}
variable {U_jet V_jet M_jet S_wt cp cn r_prec : PTm 1}
variable {errCopies errExp errOrder errRem Z_diag O_branch A_base : PTm 1}
variable {q_m Z_m H_mesh C_m U_den X_amt Y_amt gp gn E_err e_err T_s W_s w_loss R_slack d_err A_log : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G_grp B L M N_vor e_v t_hor z_H z_U : PTm 1}
variable {thresholdBody unitBody : ZT 2}
variable {principalBody selectionBody indexBody lossBody f_H f_U : PTm 2}
variable {c_center frame N_col β : ZT 1}
variable {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` + `NewtonUnitMatrix.charge`
-- ============================================================================

theorem OrderProgram.leastSampleOrders_voronoi_row_bound {Γ : List (Fm PTm 1)}
    (G_p p : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hH : Γ ⊢[PRAAx] le one H_sq)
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
        (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (two * H_sq) * f_ord.subst ![p, var 0] +
        ZT.ofNat (inst2 (discountRowGeneral (two * H_sq) r v P_pow k R_rank t_steps ell a_level
          charge lossBody) p (var 0)))
      (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_sq) r P_pow k m
        principalBody selectionBody) p (var 0))) :=
  leastSampleOrders_row_bound_general r v m H_sq F_far P_pow k R_rank t_steps ell a_level G_p p
    errCopies errExp errOrder errRem thresholdBody unitBody principalBody selectionBody indexBody
    (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp)
    lossBody hp hm hH hF hP hrv power hU hindex hbit hoff_loss hoff_T hon_J hon_split hon_T

theorem OrderProgram.leastSampleQuotient_voronoi_package_of_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hR : le one R_src ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
    (hU_jet : le one U_jet ∈ theory D_mod pt) (hV_jet : le one V_jet ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt) (hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt)
    (hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral (two * H_sq) r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory D_mod pt)
    (hoff_above : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (le M p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory D_mod pt)
    (hrows_spec : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
          (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
          inst2 selectionBody p (var 0) ≐ one) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          eqb p ell * a_level ≐ zero) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * F_far * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
      ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
      theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
      theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (frame - ZT.ofNat one)) ∈ theory D_mod pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      gramCrossComparison g K_s frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s frame) ∈ theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) := by
  intro charge f_ord y g
  have hD : le one (two * H_sq) ∈ theory D_mod pt :=
    ipra_fact [hH_sq] => Common.one_le_two_mul _ hH_sq
  have hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat (two * H_sq) * f_ord.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral (two * H_sq) r v P_pow k R_rank t_steps ell a_level
            charge lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_sq) r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt := by
    intro p hp
    obtain ⟨G_p, hidx, hbit, hoff_loss, hoff_T, hon_J, hon_split, hon_T⟩ := hrows_spec p hp
    have hUp := hU_all p
    exact ipra_fact [hm1, hH_sq, hF_far, hP_pow, hrv, power, hUp, hidx, hbit, hoff_loss, hoff_T,
        hon_J, hon_split, hon_T] =>
      .impI (OrderProgram.leastSampleOrders_voronoi_row_bound G_p p Prf.hyp0
        hm1.wk hH_sq.wk hF_far.wk hP_pow.wk hrv.wk power.wk
        (hUp.wk.impE Prf.hyp0) (hidx.wk.impE Prf.hyp0) (hbit.wk.impE Prf.hyp0)
        (hoff_loss.wk.impE Prf.hyp0) (hoff_T.wk.impE Prf.hyp0) (hon_J.wk.impE Prf.hyp0)
        (hon_split.wk.impE Prf.hyp0) (hon_T.wk.impE Prf.hyp0))
  have hmain := OrderProgram.sampledQuotient_voronoi_of_scalar_near_model
    (f_orders := f_ord) (D_scale := two * H_sq) (S_pow := F_far)
    ord hD hB hBM hE hG hR hK hU_jet hV_jet hN he_v het hG1 hr1 h56 pos unit power count width
    hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct paid_end hrows hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo lower
  refine ⟨hmain, ?_⟩
  intro p hp
  have hUp := hU_all p
  have hoff_p := hoff_above p hp
  exact ipra_fact [hp, hm1, hP_pow, hUp, hoff_p, hmain] =>
    localSampleTest_of_product_split r v P_pow m P_pow k R_rank errCopies errExp
      errOrder errRem (prescribed f_ord (var 0) M) g y p thresholdBody unitBody indexBody charge
      hp (prescribed_nonzero f_ord (var 0) M) hmain.andE₂.andE₂.andE₁
      (prescribed_localSampleTest_all r v P_pow m P_pow k R_rank errCopies errExp
        errOrder errRem M p thresholdBody unitBody indexBody charge hp
        (Common.one_le_mul _ _ hm1 hP_pow) hoff_p (hUp.impE hp))

theorem OrderProgram.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hR : le one R_src ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
    (hU_jet : le one U_jet ∈ theory D_mod pt) (hV_jet : le one V_jet ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt) (hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt)
    (hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral (two * H_sq) r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory D_mod pt)
    (hoff_above : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (le M p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory D_mod pt)
    (hrows_spec : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
          (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
          inst2 selectionBody p (var 0) ≐ one) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          eqb p ell * a_level ≐ zero) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * F_far * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
      ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
      theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
      theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag : le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr) ∈ theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) := by
  intro charge f_ord y g fr
  have hD : le one (two * H_sq) ∈ theory D_mod pt :=
    ipra_fact [hH_sq] => Common.one_le_two_mul _ hH_sq
  have hshort : zle
      (ZT.ofNat K_s * (ZT.ofNat (m * (c_cnt * H_jet + k * J_jet) + E_s * (num 16 * f_cnt * a_w * fact L)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt :=
    ipra_fact [lower_diag, logs_base, col_paid] => by
      have hcol := frame_column_monotone K_s E_s (m * (c_cnt * H_jet + k * J_jet)) Z_diag
        f_cnt a_w A_base (fact L) O_branch (E_s * a_w * c_cnt * l_pen) lower_diag logs_base
      ipra_zle zsl hcol + zsl col_paid
  have hrows : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      (prime p ⟶ zle (ZT.ofNat (two * H_sq) * f_ord.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral (two * H_sq) r r P_pow k R_rank t_steps ell a_level
            charge lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_sq) r P_pow k m
          principalBody selectionBody) p (var 0)))) ∈ theory D_mod pt := by
    intro p hp
    obtain ⟨G_p, hidx, hbit, hoff_loss, hoff_T, hon_J, hon_split, hon_T⟩ := hrows_spec p hp
    have hUp := hU_all p
    exact ipra_fact [hm1, hH_sq, hF_far, hP_pow, hr1, power, hUp, hidx, hbit, hoff_loss, hoff_T,
        hon_J, hon_split, hon_T] =>
      .impI (OrderProgram.leastSampleOrders_voronoi_row_bound G_p p Prf.hyp0
        hm1.wk hH_sq.wk hF_far.wk hP_pow.wk (le_refl r) power.wk
        (hUp.wk.impE Prf.hyp0) (hidx.wk.impE Prf.hyp0) (hbit.wk.impE Prf.hyp0)
        (hoff_loss.wk.impE Prf.hyp0) (hoff_T.wk.impE Prf.hyp0) (hon_J.wk.impE Prf.hyp0)
        (hon_split.wk.impE Prf.hyp0) (hon_T.wk.impE Prf.hyp0))
  have hmain := OrderProgram.balanced_sampledQuotient_voronoi_of_scalar_near_model
    (f_orders := f_ord) (D_scale := two * H_sq) (S_pow := F_far) (β := β)
    ord hD hB hBM hE hG hR hK hU_jet hV_jet hN he_v het hG1 hr1 hP_pow hEF pad pos unit
    power count width hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct paid_end
    hrows hpt_H hpt_U pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room
    scalar_lo hshort
  refine ⟨hmain, ?_⟩
  intro p hp
  have hUp := hU_all p
  have hoff_p := hoff_above p hp
  exact ipra_fact [hp, hm1, hP_pow, hUp, hoff_p, hmain] =>
    localSampleTest_of_product_split r r P_pow m P_pow k R_rank errCopies errExp
      errOrder errRem (prescribed f_ord (var 0) M) g y p thresholdBody unitBody indexBody charge
      hp (prescribed_nonzero f_ord (var 0) M) hmain.andE₂.andE₂.andE₁
      (prescribed_localSampleTest_all r r P_pow m P_pow k R_rank errCopies errExp
        errOrder errRem M p thresholdBody unitBody indexBody charge hp
        (Common.one_le_mul _ _ hm1 hP_pow) hoff_p (hUp.impE hp))

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.leastSampleQuotient_voronoi_package_of_scalar_near_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hR : le one R_src ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
    (hU_jet : le one U_jet ∈ theory D_mod pt) (hV_jet : le one V_jet ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt) (hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt)
    (hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral (two * H_sq) r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory D_mod pt)
    (hoff_above : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (le M p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory D_mod pt)
    (hrows_spec : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
          (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
          inst2 selectionBody p (var 0) ≐ one) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          eqb p ell * a_level ≐ zero) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * F_far * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
      ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
      theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
      theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (frame - ZT.ofNat one)) ∈ theory D_mod pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      gramCrossComparison g K_s frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s frame) ∈ theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) :=
  OrderProgram.leastSampleQuotient_voronoi_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hE hG hR hK hU_jet hV_jet hH_sq hF_far hP_pow hm1 hN he_v het hG1 hr1 hrv h56
    pos unit power count width hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct paid_end
    hU_all hoff_above hrows_spec hpt_H hpt_U pos_qZ scale ht hw hloss mesh_rev paid_err count_eq
    balance room scalar_lo lower

theorem TraceOrder.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hR : le one R_src ∈ theory D_mod pt) (hK : le one K_s ∈ theory D_mod pt)
    (hU_jet : le one U_jet ∈ theory D_mod pt) (hV_jet : le one V_jet ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit : le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt) (hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt)
    (hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt)
    (paid_end : endpointsPaidGeneral (two * H_sq) r P_pow k m principalBody selectionBody lossBody B L M ∈
      theory D_mod pt)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory D_mod pt)
    (hoff_above : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (le M p ⟶ zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory D_mod pt)
    (hrows_spec : ∀ p : PTm 1, lt p M ∈ theory D_mod pt →
      ∃ G_p : PTm 1,
        (prime p ⟶ le (num 9 * k * t_steps * inst2 lossBody p (var 0))
          (two * H_sq * (inst2 indexBody p (var 0) + inst2 selectionBody p (var 0)))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⋎
          inst2 selectionBody p (var 0) ≐ one) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          inst2 lossBody p (var 0) ≐ two * F_far * H_sq * (eqb p ell * a_level)) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ zero ⟶
          ZT.eq (thresholdBody.subst ![p, var 0]) (-ZT.ofNat (eqb p ell * a_level))) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          eqb p ell * a_level ≐ zero) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (ZT.ofNat G_p) (ZT.ofNat (inst2 principalBody p (var 0)) +
            ZT.ofNat k * unitBody.subst ![p, var 0])) ∈ theory D_mod pt ∧
        (prime p ⟶ inst2 selectionBody p (var 0) ≐ one ⟶
          ZT.eq (thresholdBody.subst ![p, var 0])
            (ZT.ofNat m * halfThreshold m H_sq F_far G_p (inst2 lossBody p (var 0)))) ∈
          theory D_mod pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D_mod pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D_mod pt → prime p ∈ theory D_mod pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N_vor e_v) ∈ theory D_mod pt)
    (pos_qZ : le one (q_m * Z_m) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * Z_m) * F_far * C_m * U_den) ∈ theory D_mod pt)
    (ht : (T_s ≐ C_m * (m * U_den) * X_amt) ∈ theory D_mod pt)
    (hw : (W_s ≐ C_m * (m * U_den) * Y_amt) ∈ theory D_mod pt)
    (hloss : (w_loss ≐ C_m * E_err) ∈ theory D_mod pt)
    (mesh_rev : le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
      ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
      theory D_mod pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
      theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag : le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr) ∈ theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) :=
  OrderProgram.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hE hG hR hK hU_jet hV_jet hH_sq hF_far hP_pow hm1 hN he_v het hG1 hr1 hEF pad
    pos unit power count width hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct paid_end
    hU_all hoff_above hrows_spec hpt_H hpt_U pos_qZ scale ht hw hloss mesh_rev paid_err count_eq
    balance room scalar_lo lower_diag logs_base col_paid

#print axioms OrderProgram.leastSampleOrders_voronoi_row_bound
#print axioms OrderProgram.leastSampleQuotient_voronoi_package_of_scalar_near_model
#print axioms OrderProgram.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model
#print axioms TraceOrder.leastSampleQuotient_voronoi_package_of_scalar_near_model
#print axioms TraceOrder.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
