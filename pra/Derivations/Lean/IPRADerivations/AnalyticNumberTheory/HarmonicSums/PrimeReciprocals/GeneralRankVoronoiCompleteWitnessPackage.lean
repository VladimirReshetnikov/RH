import IPRADerivations.Analysis.Integration.Quadrature.PoweredPiBracketBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DirectJetAndFrameColumnBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankLeastSampleOrders
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankPrescribedQuotientComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SampledVolumeAndCubicHeckeMargins
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiLeastSamplePackage

/-! # Complete general-rank `(r, v)` Voronoi witness packages

Unites `PoweredPiBracketBounds`, `SampledVolumeAndCubicHeckeMargins`,
`DirectJetAndFrameColumnBounds`, `GeneralRankLeastSampleOrders`, and
`GeneralRankVoronoiLeastSamplePackage` into 4 end-to-end `PRAModel` theorems
outside `GRH/` with zero `GRH/` imports:
1. `OrderProgram.complete_voronoi_witness_package_of_scalar_near_model`
2. `OrderProgram.balanced_complete_voronoi_witness_package_of_scalar_near_model`
3. `TraceOrder.complete_voronoi_witness_package_of_scalar_near_model`
4. `TraceOrder.balanced_complete_voronoi_witness_package_of_scalar_near_model`

For a single concrete witness pair `(g, y)` over `OrderProgram.enlarged.classNumber`
(or `traceToOrderProgram A c`) paired with `NewtonUnitMatrix.charge N_vor t_hor`,
each theorem automatically discharges `hrows`, `lift`, `direct`, `upper`, `est`,
and `lower`, and simultaneously establishes:
- `nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M)`,
- `sampledCost` and `sampledLift` on `y`,
- the full compensated harmonic-ceiling `harmonicVolumeTest` on `y`,
- `gramCrossComparison`, `under`, and the `signedBlockPrice` upper estimate on `g`, AND
- `localSampleTest` at every prime `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness
  (sampledCost sampledLift sampledWitness scaledJet)
open LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds
  (directJetDenominator directJetDenominator_pos directJetNumerator directJetNumerator_pos
   frame_lower_of_diagram_column_aux frame_lower_of_diagram_column_balanced sourceAllowance20)
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation (allowanceGeneral)
open LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
  (leastSampleOrders localSampleTest)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison
  (gramCrossComparison signedBlockPrice_estimate_of_gramCross)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (endpointsPaidGeneral)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open LeanProofs.IPRA.Analysis.PoweredPiBracketBounds
  (denominator grid_positive numerator piDen piNum precision)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero prescribed)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins
  (archAllowance harmonicVolumeTest sampledWitness_volumeTest_and_gram_upper_of_cubic_mesh)
open LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison (sampledQuotient)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
  (paid_on_mesh sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.IntOrder (zabs)

variable {D_mod : PRAModel} {pt : D_mod.V}
variable {r v H_sq P_pow F_far k m R_rank t_steps ell a_level : PTm 1}
variable {K_s E_s c_cnt a_w b_w f_cnt G_s H_jet l_pen Z_pad : PTm 1}
variable {w_off u_fix I_prin D_disc p_lvl V_per M_jet cp cn r_prec p_exp i_pi : PTm 1}
variable {X_far D_vol P_deg M_src B_vol L_vol x_cut : PTm 1}
variable {errCopies errExp errOrder errRem Z_diag O_branch A_base : PTm 1}
variable {q_m Z_m H_mesh C_m U_den X_amt Y_amt gp gn E_err e_err T_s W_s w_loss R_slack d_err A_log : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G_grp B L M N_vor e_v t_hor z_H z_U : PTm 1}
variable {thresholdBody unitBody : ZT 2}
variable {principalBody selectionBody indexBody lossBody f_H f_U : PTm 2}
variable {c_center N_col β : ZT 1}
variable {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: Complete `OrderProgram.enlarged.classNumber` + Voronoi packages
-- ============================================================================

theorem OrderProgram.complete_voronoi_witness_package_of_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      (E_s * cn + E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        E_s * (fact L + cp) +
          (E_s * (harmonicLogNumerator M_jet I_prin (fact L) +
              harmonicLogNumerator M_jet (denominator (precision p_exp)) (fact L)) +
            harmonicLogNumerator M_jet D_disc (fact L))) ∈ theory D_mod pt)
    (center_lo : zle (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r_prec * fact L) * c_center + ZT.ofNat (fact L * G_s)) ∈ theory D_mod pt)
    (center_hi : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (high_src : le (num 192) M_src ∈ theory D_mod pt)
    (mesh_vol : le (num 72) B_vol ∈ theory D_mod pt)
    (later_vol : le (B_vol * succ b_w) L_vol ∈ theory D_mod pt)
    (hx_sq : le x_cut (m * m) ∈ theory D_mod pt)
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
    (mesh_rev :
      let R_src := sourceScale b_w M_src m
      le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
        ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
        theory D_mod pt)
    (paid_err :
      let R_src := sourceScale b_w M_src m
      le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
        theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (aux_paid :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt) :
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * fact L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow v r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s (fact L) S_wt G_s k
        (P_pow * m * v) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s (fact L) (P_pow * m) v k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus v r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) := by
  intro v_off S_wt J_jet U_jet V_jet C_src K_src Q_cost R_src T_scale W_arch γ charge f_ord y g fr
  have hv1 : le one v ∈ theory D_mod pt :=
    ipra_fact [hr1, hrv] => le_trans hr1 hrv
  have hK_le : le K_src (m * C_src) ∈ theory D_mod pt :=
    ipra_fact [hx_sq] => by dsimp only [K_src, C_src]; ipra_le 𝔞 (f_cnt * b_w) * sl hx_sq
  have hR_src : le one R_src ∈ theory D_mod pt :=
    ipra_fact [hb1, high_src, mesh_vol, later_vol, hm1, hk1, hK_le] =>
      (paid_on_mesh b_w M_src B_vol L_vol m k T_scale C_src K_src (T_scale * K_src)
        hb1 high_src mesh_vol later_vol hm1 hk1 hK_le (.eqRefl _)).andE₁
  have hU_jet : le one U_jet ∈ theory D_mod pt :=
    ipra_fact [hI, hD_disc] =>
      directJetDenominator_pos b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi) hI hD_disc
        (LeanProofs.IPRA.Analysis.GammaEulerMesh.factorial_positive _)
  have hV_jet : le one V_jet ∈ theory D_mod pt :=
    ipra_fact [hj_pi] =>
      directJetNumerator_pos E_s S_wt (piNum i_pi)
        (grid_positive p_exp i_pi hj_pi).andE₂.andE₂.andE₁
  have hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt :=
    ipra_fact [huf, hwb] => by
      have hsplit := eq_add_of_le huf
      have h1 := add_le_add_left (u_fix * b_w) (mul_le_mul_left v_off hwb)
      exact le_congr (.eqRefl _) (((congrMul hsplit (.eqRefl b_w)).eqTrans (add_mul _ _ _)).eqSymm) h1
  have hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt :=
    ipra_fact [hb1] => le_congr (Common.mul_one_right f_cnt) (.eqRefl _) (mul_le_mul_left f_cnt hb1)
  have hdirect : under U_jet V_jet (M_jet * fact L)
      (LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness.diagramPrice
        M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt :=
    ipra_fact [hr_prec, hmesh_jet, hI, hD_disc, hp_lvl, huf, hwb, hj_pi, fb, fi, fd, fp, fP, fQ, paid_harm] =>
      (LeanProofs.IPRA.Analysis.PoweredPiBracketBounds.under_directJet_and_reciprocal_at_pi_sample
        b_w w_off u_fix f_cnt I_prin D_disc p_lvl E_s V_per M_jet L cp cn p_exp i_pi
        (le_trans hr_prec hmesh_jet) hI hD_disc hp_lvl huf hwb hj_pi fb fi fd fp fP fQ paid_harm).andE₁
  have hlower : zle
      (ZT.ofNat (P_pow * K_s) *
        (ZT.ofNat (r * m * c_cnt * H_jet + v * m * k * J_jet + r * E_s * (num 16 * f_cnt * a_w * fact L)) -
          ZT.ofNat (r * E_s * a_w * c_cnt * l_pen)))
      (ZT.ofNat (E_s * fact L) * (fr - ZT.ofNat one)) ∈ theory D_mod pt :=
    ipra_fact [hP_pow, hr1, hrv, hEF, pad, lower_diag, logs_base, col_paid, aux_paid] =>
      frame_lower_of_diagram_column_aux hP_pow hr1 hrv hEF pad lower_diag logs_base col_paid aux_paid
  have hpkg := OrderProgram.leastSampleQuotient_voronoi_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (U_jet := U_jet) (V_jet := V_jet) (M_jet := M_jet) (S_wt := S_wt)
    (Q_cost := Q_cost) (R_src := R_src) (J_jet := J_jet) (frame := fr)
    ord hB hBM hE hG hR_src hK hU_jet hV_jet hH_sq hF_far hP_pow hm1 hN he_v het hG1
    hr1 hrv h56 pos unit_pos_prod power count width hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet
    center_hi hdirect paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo hlower
  have hpkg1 := hpkg.1
  have hvol_all := ipra_fact [hb1, hE, hX_far, hD_vol, hP_pow, hm1, hv1, hk1, hf1, hG, hI, hD_disc,
      hp_lvl, huf, hwb, hr_prec, hkr, hp_ge, hmesh_jet, h384, hlen12, hj_pi, fb, fi, fd, fp, fP, fQ,
      paid_harm, center_lo, center_hi, high_src, mesh_vol, later_vol, hx_sq] =>
    sampledWitness_volumeTest_and_gram_upper_of_cubic_mesh
      b_w w_off u_fix f_cnt I_prin D_disc p_lvl E_s V_per M_jet L cp cn p_exp i_pi
      X_far D_vol P_deg P_pow m v k G_s r_prec M_src B_vol L_vol x_cut c_center
      hb1 hE hX_far hD_vol hP_pow hm1 hv1 hk1 hf1 hG hI hD_disc hp_lvl huf hwb
      hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ
      paid_harm center_lo center_hi high_src mesh_vol later_vol hx_sq
  have hest := ipra_fact [hK, hEF, hpkg1] =>
    signedBlockPrice_estimate_of_gramCross hK hEF hpkg1.andE₁ hpkg1.andE₂.andE₂.andE₂.andE₂.andE₁
  refine ⟨?_, hpkg.2⟩
  exact ipra_fact [hpkg1, hvol_all, hest] =>
    .andI hpkg1.andE₁
      (.andI hpkg1.andE₂.andE₁
        (.andI hpkg1.andE₂.andE₂.andE₁
          (.andI hpkg1.andE₂.andE₂.andE₂.andE₁
            (.andI hvol_all.andE₂.andE₂.andE₁
              (.andI hvol_all.andE₂.andE₂.andE₂.andE₁
                (.andI hpkg1.andE₂.andE₂.andE₂.andE₂.andE₁ hest))))))

theorem OrderProgram.balanced_complete_voronoi_witness_package_of_scalar_near_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      (E_s * cn + E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        E_s * (fact L + cp) +
          (E_s * (harmonicLogNumerator M_jet I_prin (fact L) +
              harmonicLogNumerator M_jet (denominator (precision p_exp)) (fact L)) +
            harmonicLogNumerator M_jet D_disc (fact L))) ∈ theory D_mod pt)
    (center_lo : zle (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r_prec * fact L) * c_center + ZT.ofNat (fact L * G_s)) ∈ theory D_mod pt)
    (center_hi : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (high_src : le (num 192) M_src ∈ theory D_mod pt)
    (mesh_vol : le (num 72) B_vol ∈ theory D_mod pt)
    (later_vol : le (B_vol * succ b_w) L_vol ∈ theory D_mod pt)
    (hx_sq : le x_cut (m * m) ∈ theory D_mod pt)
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
    (mesh_rev :
      let R_src := sourceScale b_w M_src m
      le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
        ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
        theory D_mod pt)
    (paid_err :
      let R_src := sourceScale b_w M_src m
      le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
        theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * fact L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s (fact L) S_wt G_s k
        (P_pow * m * r) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s (fact L) (P_pow * m) r k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) := by
  intro v_off S_wt J_jet U_jet V_jet C_src K_src Q_cost R_src T_scale W_arch γ charge f_ord y g fr
  have hK_le : le K_src (m * C_src) ∈ theory D_mod pt :=
    ipra_fact [hx_sq] => by dsimp only [K_src, C_src]; ipra_le 𝔞 (f_cnt * b_w) * sl hx_sq
  have hR_src : le one R_src ∈ theory D_mod pt :=
    ipra_fact [hb1, high_src, mesh_vol, later_vol, hm1, hk1, hK_le] =>
      (paid_on_mesh b_w M_src B_vol L_vol m k T_scale C_src K_src (T_scale * K_src)
        hb1 high_src mesh_vol later_vol hm1 hk1 hK_le (.eqRefl _)).andE₁
  have hU_jet : le one U_jet ∈ theory D_mod pt :=
    ipra_fact [hI, hD_disc] =>
      directJetDenominator_pos b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi) hI hD_disc
        (LeanProofs.IPRA.Analysis.GammaEulerMesh.factorial_positive _)
  have hV_jet : le one V_jet ∈ theory D_mod pt :=
    ipra_fact [hj_pi] =>
      directJetNumerator_pos E_s S_wt (piNum i_pi)
        (grid_positive p_exp i_pi hj_pi).andE₂.andE₂.andE₁
  have hsize_jet : le S_wt (f_cnt * b_w) ∈ theory D_mod pt :=
    ipra_fact [huf, hwb] => by
      have hsplit := eq_add_of_le huf
      have h1 := add_le_add_left (u_fix * b_w) (mul_le_mul_left v_off hwb)
      exact le_congr (.eqRefl _) (((congrMul hsplit (.eqRefl b_w)).eqTrans (add_mul _ _ _)).eqSymm) h1
  have hcnt_jet : le f_cnt (f_cnt * b_w) ∈ theory D_mod pt :=
    ipra_fact [hb1] => le_congr (Common.mul_one_right f_cnt) (.eqRefl _) (mul_le_mul_left f_cnt hb1)
  have hdirect : under U_jet V_jet (M_jet * fact L)
      (LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness.diagramPrice
        M_jet (fact L) J_jet E_s S_wt f_cnt zero zero zero cp cn) ∈ theory D_mod pt :=
    ipra_fact [hr_prec, hmesh_jet, hI, hD_disc, hp_lvl, huf, hwb, hj_pi, fb, fi, fd, fp, fP, fQ, paid_harm] =>
      (LeanProofs.IPRA.Analysis.PoweredPiBracketBounds.under_directJet_and_reciprocal_at_pi_sample
        b_w w_off u_fix f_cnt I_prin D_disc p_lvl E_s V_per M_jet L cp cn p_exp i_pi
        (le_trans hr_prec hmesh_jet) hI hD_disc hp_lvl huf hwb hj_pi fb fi fd fp fP fQ paid_harm).andE₁
  have hpkg := OrderProgram.balanced_leastSampleQuotient_voronoi_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (U_jet := U_jet) (V_jet := V_jet) (M_jet := M_jet) (S_wt := S_wt)
    (Q_cost := Q_cost) (R_src := R_src) (J_jet := J_jet) (β := β)
    ord hB hBM hE hG hR_src hK hU_jet hV_jet hH_sq hF_far hP_pow hm1 hN he_v het hG1
    hr1 hEF pad pos unit_pos_prod power count width hell hr_prec hkr hmesh_jet hsize_jet hcnt_jet
    center_hi hdirect paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo
    lower_diag logs_base col_paid
  have hpkg1 := hpkg.1
  have hvol_all := ipra_fact [hb1, hE, hX_far, hD_vol, hP_pow, hm1, hr1, hk1, hf1, hG, hI, hD_disc,
      hp_lvl, huf, hwb, hr_prec, hkr, hp_ge, hmesh_jet, h384, hlen12, hj_pi, fb, fi, fd, fp, fP, fQ,
      paid_harm, center_lo, center_hi, high_src, mesh_vol, later_vol, hx_sq] =>
    sampledWitness_volumeTest_and_gram_upper_of_cubic_mesh
      b_w w_off u_fix f_cnt I_prin D_disc p_lvl E_s V_per M_jet L cp cn p_exp i_pi
      X_far D_vol P_deg P_pow m r k G_s r_prec M_src B_vol L_vol x_cut c_center
      hb1 hE hX_far hD_vol hP_pow hm1 hr1 hk1 hf1 hG hI hD_disc hp_lvl huf hwb
      hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ
      paid_harm center_lo center_hi high_src mesh_vol later_vol hx_sq
  have hest := ipra_fact [hK, hEF, hpkg1] =>
    signedBlockPrice_estimate_of_gramCross hK hEF hpkg1.andE₁ hpkg1.andE₂.andE₂.andE₂.andE₂.andE₁
  refine ⟨?_, hpkg.2⟩
  exact ipra_fact [hpkg1, hvol_all, hest] =>
    .andI hpkg1.andE₁
      (.andI hpkg1.andE₂.andE₁
        (.andI hpkg1.andE₂.andE₂.andE₁
          (.andI hpkg1.andE₂.andE₂.andE₂.andE₁
            (.andI hvol_all.andE₂.andE₂.andE₁
              (.andI hvol_all.andE₂.andE₂.andE₂.andE₁
                (.andI hpkg1.andE₂.andE₂.andE₂.andE₂.andE₁ hest))))))

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.complete_voronoi_witness_package_of_scalar_near_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      (E_s * cn + E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        E_s * (fact L + cp) +
          (E_s * (harmonicLogNumerator M_jet I_prin (fact L) +
              harmonicLogNumerator M_jet (denominator (precision p_exp)) (fact L)) +
            harmonicLogNumerator M_jet D_disc (fact L))) ∈ theory D_mod pt)
    (center_lo : zle (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r_prec * fact L) * c_center + ZT.ofNat (fact L * G_s)) ∈ theory D_mod pt)
    (center_hi : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (high_src : le (num 192) M_src ∈ theory D_mod pt)
    (mesh_vol : le (num 72) B_vol ∈ theory D_mod pt)
    (later_vol : le (B_vol * succ b_w) L_vol ∈ theory D_mod pt)
    (hx_sq : le x_cut (m * m) ∈ theory D_mod pt)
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
    (mesh_rev :
      let R_src := sourceScale b_w M_src m
      le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
        ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
        theory D_mod pt)
    (paid_err :
      let R_src := sourceScale b_w M_src m
      le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
        theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (aux_paid :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt) :
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * fact L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow v r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s (fact L) S_wt G_s k
        (P_pow * m * v) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s (fact L) (P_pow * m) v k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus v r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) :=
  OrderProgram.complete_voronoi_witness_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hE hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hrv h56 hEF pad pos unit_pos_prod power count width hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo
    lower_diag logs_base col_paid aux_paid

theorem TraceOrder.balanced_complete_voronoi_witness_package_of_scalar_near_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hE : le one E_s ∈ theory D_mod pt) (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt)
    (hEF : le one (E_s * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * E_s * f_cnt * a_w) ∈ theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt) (width : le (m * b_w) a_w ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      (E_s * cn + E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        E_s * (fact L + cp) +
          (E_s * (harmonicLogNumerator M_jet I_prin (fact L) +
              harmonicLogNumerator M_jet (denominator (precision p_exp)) (fact L)) +
            harmonicLogNumerator M_jet D_disc (fact L))) ∈ theory D_mod pt)
    (center_lo : zle (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r_prec * fact L) * c_center + ZT.ofNat (fact L * G_s)) ∈ theory D_mod pt)
    (center_hi : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G_s) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G_s)) ∈
      theory D_mod pt)
    (high_src : le (num 192) M_src ∈ theory D_mod pt)
    (mesh_vol : le (num 72) B_vol ∈ theory D_mod pt)
    (later_vol : le (B_vol * succ b_w) L_vol ∈ theory D_mod pt)
    (hx_sq : le x_cut (m * m) ∈ theory D_mod pt)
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
    (mesh_rev :
      let R_src := sourceScale b_w M_src m
      le ((G_s * (num 64 * R_src)) * fact L * Y_amt + (G_s * (num 64 * R_src)) * H_mesh * gp)
        ((G_s * (num 64 * R_src)) * fact L * X_amt + (G_s * (num 64 * R_src)) * H_mesh * gn + e_err) ∈
        theory D_mod pt)
    (paid_err :
      let R_src := sourceScale b_w M_src m
      le (num 3 * (m * U_den) * e_err) ((G_s * (num 64 * R_src)) * fact L * E_err) ∈
        theory D_mod pt)
    (count_eq : (f_cnt ≐ c_cnt * q_m) ∈ theory D_mod pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      (q_m * Z_m * (F_far * c_cnt * m * H_jet) + F_far * Z_m * R_slack + E_s * m * b_w * gp ≐
        q_m * Z_m * (F_far * c_cnt * E_s * a_w * l_pen + E_s * m * X) + E_s * m * b_w * gn +
          E_s * F_far * a_w * Z_m * (m * d_err + num 32 * f_cnt * A_log)) ∈ theory D_mod pt)
    (room : le R_slack (f_cnt * E_s * a_w * (num 4 * fact L + num 32 * A_log)) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m a_w f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid : zle
      (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * fact L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * fact L) Z_pad N_col β
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s (fact L) S_wt G_s k
        (P_pow * m * r) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s (fact L) (P_pow * m) r k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * fact L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * fact L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) :=
  OrderProgram.balanced_complete_voronoi_witness_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hE hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count width hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq balance room scalar_lo
    lower_diag logs_base col_paid

#print axioms OrderProgram.complete_voronoi_witness_package_of_scalar_near_model
#print axioms OrderProgram.balanced_complete_voronoi_witness_package_of_scalar_near_model
#print axioms TraceOrder.complete_voronoi_witness_package_of_scalar_near_model
#print axioms TraceOrder.balanced_complete_voronoi_witness_package_of_scalar_near_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
