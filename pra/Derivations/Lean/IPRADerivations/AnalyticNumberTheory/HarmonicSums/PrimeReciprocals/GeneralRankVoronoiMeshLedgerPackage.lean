import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.MonicNormHeightAndRateBudgets
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiWindowedWitnessPackage
import IPRADerivations.Foundations.HeightBudgetsAndVolumeCancellation

/-! # General-rank `(r, v)` Voronoi witness packages with settled mesh ledgers

Unites `HeightBudgetsAndVolumeCancellation`, `MonicNormHeightAndRateBudgets`, and
`GeneralRankVoronoiWindowedWitnessPackage` into zero-`GRH` end-to-end theorems
outside `GRH/`:
1. `settled_arch_and_finite_meshPriceCheck_of_volume_budget`: arbitrary-arity
   `Prf PRAAx` theorem chaining `cancel_volume_budget`, `settle_volume_fees`,
   `chainCredit_reduced`, `chainCredit_apply_meshPriceCheck`,
   `HeightBudget.balance_meshPriceCheck`, `toGramRates_positive`, and
   `toGramRates_fits_padded_arch`.
2. `OrderProgram.mesh_ledger_voronoi_witness_package_model` and
   `OrderProgram.balanced_mesh_ledger_voronoi_witness_package_model`.
3. `TraceOrder.mesh_ledger_voronoi_witness_package_model` and
   `TraceOrder.balanced_mesh_ledger_voronoi_witness_package_model`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness
  (sampledCost sampledLift sampledWitness scaledJet)
open LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds
  (directJetDenominator directJetNumerator sourceAllowance20)
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation (allowanceGeneral)
open LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
  (leastSampleOrders localSampleTest)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison (gramCrossComparison)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget (endpointsPaidGeneral)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_fits_padded_arch toGramRates_positive)
open LeanProofs.IPRA.Analysis.PoweredPiBracketBounds
  (denominator numerator piDen piNum precision)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (bottom top under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero prescribed)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins
  (archAllowance harmonicVolumeTest)
open LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison (sampledQuotient)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget (sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (traceToOrderProgram)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget cancel_volume_budget chainCredit_apply_meshPriceCheck chainCredit_reduced
   completionHeightDifference directionCredit directionDivisor meshPriceCheck
   settle_volume_fees volumeCancellationTests)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets (rankFactor)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Combined volume-cancellation, fee-settlement, and rate-budget theorem
-- ============================================================================

/-- Chains volume cancellation, cubic volume fee settlement, optional surplus
chain-credit reduction, arch/finite `HeightBudget` splitting, and padded
`GramRates` positivity and affordability in `Prf PRAAx` at arbitrary arity `n`. -/
theorem settled_arch_and_finite_meshPriceCheck_of_volume_budget
    {n : ℕ} {Γ : List (Fm PTm n)}
    (b : HeightBudget n) (k_col r v N_far base ℓ loss idx D_den f_cnt F_lvl S_far : PTm n)
    (m_lift g_places a_w k_rank c_cnt A_log P_log L_base Z_den round_term : PTm n)
    (Y_log W_mean R_diag O_branch q_tot u_fix X_log T_log H_jet J_rows U_col Δ_gap d_err e_sur h_keep : PTm n)
    (C_com K_err : PTm n)
    (hD : Γ ⊢[PRAAx] le one D_den)
    (hrv : Γ ⊢[PRAAx] le r v)
    (bfits : Γ ⊢[PRAAx] b.fits)
    (count_eq : Γ ⊢[PRAAx] f_cnt ≐ c_cnt * q_tot)
    (mean_eq : Γ ⊢[PRAAx] W_mean + u_fix * X_log + f_cnt * T_log + d_err ≐ f_cnt * Y_log + u_fix * T_log)
    (rows_eq : Γ ⊢[PRAAx] m_lift * (c_cnt * H_jet + k_rank * J_rows) +
      two * c_cnt * m_lift * a_w * d_err + e_sur ≐ R_diag + (two * f_cnt) * O_branch)
    (gap_eq : Γ ⊢[PRAAx] (two * f_cnt) * U_col + Δ_gap ≐ S_far * J_rows)
    (keep_le : Γ ⊢[PRAAx] le h_keep e_sur)
    (vol_tests : Γ ⊢[PRAAx] volumeCancellationTests b (monus k_col r) r v N_far base ℓ loss idx
      D_den (two * f_cnt) F_lvl S_far m_lift a_w k_rank c_cnt H_jet J_rows P_log Δ_gap)
    (reserve : Γ ⊢[PRAAx] le (num 11 * r * ℓ + num 4) (r * (C_com * K_err)))
    (jet_fee : Γ ⊢[PRAAx] le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ * (F_lvl * F_lvl * F_lvl)))
    (round_fee : Γ ⊢[PRAAx] le (D_den * round_term) (ℓ * F_lvl))
    (loss_fee : Γ ⊢[PRAAx] le (D_den * g_places * a_w * (L_base * L_base * L_base))
      (ℓ * (Z_den * Z_den * Z_den))) :
    let u := monus k_col r
    let E := two * f_cnt
    let t := completionHeightDifference N_far base ℓ r v zero loss
      (two * (r * ℓ) + r * C_com * K_err) zero zero zero idx
    let z := toGramRates b D_den u
    Γ ⊢[PRAAx]
      meshPriceCheck r D_den one (directionDivisor F_lvl E m_lift q_tot) F_lvl
        Z_den S_far m_lift g_places a_w L_base round_term
        (b.padded.arch u + b.padded.finite u) t
        (directionCredit F_lvl f_cnt E m_lift a_w k_rank c_cnt A_log P_log Y_log W_mean
          R_diag O_branch q_tot u_fix X_log T_log S_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (b.padded.arch u))
        (top D_den (b.padded.arch u) * z.denominator k_col r) := by
  intro u E t z
  have hcomp := cancel_volume_budget b u r v N_far base ℓ loss idx
    D_den E F_lvl S_far m_lift a_w k_rank c_cnt H_jet J_rows P_log Δ_gap U_col C_com K_err
    hrv gap_eq vol_tests
  have hsettled := settle_volume_fees r ℓ D_den (C_com * K_err) E F_lvl S_far Z_den
    m_lift g_places a_w k_rank c_cnt A_log P_log L_base H_jet U_col round_term
    (b.padded.total u) t f_cnt hcomp reserve jet_fee round_fee loss_fee
  have hcredit_h := chainCredit_reduced F_lvl f_cnt m_lift a_w k_rank c_cnt A_log P_log Y_log
    W_mean R_diag O_branch q_tot u_fix X_log T_log S_far Δ_gap H_jet U_col J_rows d_err e_sur h_keep
    count_eq mean_eq rows_eq gap_eq keep_le
  have hzero_le : Γ ⊢[PRAAx] zle
      (ZT.ofNat q_tot * LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation.chainCredit
        F_lvl f_cnt E m_lift a_w k_rank c_cnt A_log P_log S_far H_jet U_col zero)
      (directionCredit F_lvl f_cnt E m_lift a_w k_rank c_cnt A_log P_log Y_log W_mean
        R_diag O_branch q_tot u_fix X_log T_log S_far Δ_gap) := by
    have hz : Γ ⊢[PRAAx] le zero h_keep := zero_le h_keep
    dsimp only [E, LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation.chainCredit,
      directionCredit] at hcredit_h ⊢
    ipra_zle zsl hcredit_h + 𝔞 (q_tot * (F_lvl * F_lvl * S_far)) * sl hz
  have hdir := chainCredit_apply_meshPriceCheck r D_den one F_lvl Z_den S_far m_lift g_places
    a_w L_base round_term F_lvl E m_lift q_tot (b.padded.total u) t _ _ hzero_le hsettled
  have hbal := b.padded.balance_meshPriceCheck u r D_den one (directionDivisor F_lvl E m_lift q_tot)
    F_lvl Z_den S_far m_lift g_places a_w L_base round_term t _ bfits hdir
  exact .andI hbal (.andI (toGramRates_positive b D_den u hD)
    (toGramRates_fits_padded_arch b k_col r D_den hD))

-- ============================================================================
-- Section 2: Combined `OrderProgram` and `TraceOrder` mesh-ledger packages
-- ============================================================================

variable {D_mod : PRAModel} {pt : D_mod.V}
variable {r v H_sq P_pow F_far k m R_rank t_steps ell a_level : PTm 1}
variable {K_s G_s c_cnt b_w f_cnt l_pen Z_pad : PTm 1}
variable {w_off u_fix I_prin D_disc p_lvl V_per M_jet cp cn r_prec p_exp i_pi : PTm 1}
variable {X_far D_vol P_deg M_src B_vol L_vol x_cut : PTm 1}
variable {errCopies errExp errOrder errRem Z_diag O_branch A_base : PTm 1}
variable {q_m N_bal B_bal H_mesh C_m U_den X_amt Y_amt gp gn E_err e_err T_s W_s w_loss : PTm 1}
variable {W_mean y_log t_log : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G_grp B L M N_vor e_v t_hor z_H z_U : PTm 1}
variable {thresholdBody unitBody : ZT 2}
variable {principalBody selectionBody indexBody lossBody f_H f_U : PTm 2}
variable {c_center N_col β : ZT 1}
variable {P : OrderProgram} {A : TraceOrder 1}
variable {h_b : HeightBudget 1}
variable {k_col N_hb base_hb ℓ_hb loss_hb idx_hb D_den g_places L_base Z_den round_term : PTm 1}
variable {R_diag O_branch_hb U_col Δ_gap e_sur h_keep C_com K_err : PTm 1}

theorem OrderProgram.mesh_ledger_voronoi_witness_package_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (hN7 : le (num 7) N_vor ∈ theory D_mod pt)
    (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (hrank_frac : le (rankFactor N_vor b_w * v) ((rankFactor N_vor b_w + one) * r) ∈
      theory D_mod pt)
    (hEF : le one ((two * f_cnt) * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * (two * f_cnt) * f_cnt * (m * b_w)) ∈
        theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (hfact_a : le (M_jet * fact (m * b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      ((two * f_cnt) * cn + (two * f_cnt) * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        (two * f_cnt) * (fact L + cp) +
          ((two * f_cnt) * (harmonicLogNumerator M_jet I_prin (fact L) +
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
    (pos_qZ : le one (q_m * (N_bal * B_bal)) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * (N_bal * B_bal)) * F_far * C_m * U_den) ∈ theory D_mod pt)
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
    (mean_lo :
      let Y_log := harmonicLogNumerator M_jet (m * b_w) (fact L)
      le (W_mean + u_fix * y_log + f_cnt * t_log) (f_cnt * Y_log + u_fix * t_log) ∈ theory D_mod pt)
    (level :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (f_cnt * E_s * m * (J_bal + a_w * F_L) + E_s * m * a_w * W_mean + f_cnt * a_w * m * C_per)
        (f_cnt * E_s * m * a_w * Y_log + f_cnt * a_w * E_s * l_pen + f_cnt * a_w * m * G_per +
          num 32 * (f_cnt * E_s * a_w) * A_log) ∈ theory D_mod pt)
    (placement :
      let E_s := two * f_cnt
      let F_L := fact L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (E_s * l_pen + m * G_per) (two * m * W_mean + m * C_per + num 4 * F_L) ∈ theory D_mod pt)
    (gain :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let h := m * B_bal * (N_bal * F_far)
      (q_m * (N_bal * B_bal) * X + b_w * (gn + h * (u_fix * t_log + c_cnt * q_m * cn)) ≐
        b_w * (gp + h * (u_fix * y_log + c_cnt * q_m * (t_log + cp)))) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m (m * b_w) f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      let H_jet := E_s * J_bal + a_w * V_per
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid :
      let E_s := two * f_cnt
      let a_w := m * b_w
      zle (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (aux_paid :
      let E_s := two * f_cnt
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt)
    (hD_den : le one D_den ∈ theory D_mod pt)
    (bfits : h_b.fits ∈ theory D_mod pt)
    (rows_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      let d_err := LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log Y_log
      (m * (c_cnt * H_jet + k * J_bal) + two * c_cnt * m * a_w * d_err + e_sur ≐
        R_diag + E_s * O_branch_hb) ∈ theory D_mod pt)
    (gap_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      (E_s * U_col + Δ_gap ≐ F_far * J_bal) ∈ theory D_mod pt)
    (keep_le : le h_keep e_sur ∈ theory D_mod pt)
    (vol_tests :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      volumeCancellationTests h_b (monus k_col r) r v N_hb base_hb ℓ_hb loss_hb idx_hb
        D_den E_s F_L F_far m a_w k c_cnt H_jet J_bal l_pen Δ_gap ∈ theory D_mod pt)
    (reserve : le (num 11 * r * ℓ_hb + num 4) (r * (C_com * K_err)) ∈ theory D_mod pt)
    (jet_fee :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (round_fee : le (D_den * round_term) (ℓ_hb * fact L) ∈ theory D_mod pt)
    (loss_fee :
      let a_w := m * b_w
      le (D_den * g_places * a_w * (L_base * L_base * L_base)) (ℓ_hb * (Z_den * Z_den * Z_den)) ∈
        theory D_mod pt) :
    let E_s := two * f_cnt
    let a_w := m * b_w
    let F_L := fact L
    let Y_log := harmonicLogNumerator M_jet a_w F_L
    let A_log := harmonicLogNumerator M_jet b_w F_L
    let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
    let _H_jet := E_s * J_bal + a_w * V_per
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * F_L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow v r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s F_L S_wt G_s k
        (P_pow * m * v) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s F_L (P_pow * m) v k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * F_L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * F_L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus v r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) ∧
    (meshPriceCheck r D_den one (directionDivisor F_L E_s m q_m) F_L
        Z_den F_far m g_places a_w L_base round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator k_col r)) ∈ theory D_mod pt := by
  have hw_pkg := OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def) (P_deg := P_deg)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (N_bal := N_bal) (B_bal := B_bal) (W_mean := W_mean) (y_log := y_log) (t_log := t_log)
    ord hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid
  have hledger := ipra_fact [hD_den, hrv, bfits, count_eq, mean_lo, rows_eq, gap_eq, keep_le,
      vol_tests, reserve, jet_fee, round_fee, loss_fee] =>
    settled_arch_and_finite_meshPriceCheck_of_volume_budget
      h_b k_col r v N_hb base_hb ℓ_hb loss_hb idx_hb D_den f_cnt (fact L) F_far
      m g_places (m * b_w) k c_cnt (harmonicLogNumerator M_jet b_w (fact L)) l_pen L_base Z_den round_term
      (harmonicLogNumerator M_jet (m * b_w) (fact L)) W_mean R_diag O_branch_hb q_m u_fix y_log t_log
      ((two * f_cnt) * harmonicLogNumerator M_jet (fact (m * b_w)) (fact L) + (m * b_w) * V_per)
      (harmonicLogNumerator M_jet (fact (m * b_w)) (fact L)) U_col Δ_gap
      (LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log (harmonicLogNumerator M_jet (m * b_w) (fact L)))
      e_sur h_keep C_com K_err
      hD_den hrv bfits count_eq (eq_add_of_le mean_lo).eqSymm rows_eq gap_eq keep_le
      vol_tests reserve jet_fee round_fee loss_fee
  exact ⟨hw_pkg.1, hw_pkg.2, hledger⟩

theorem OrderProgram.balanced_mesh_ledger_voronoi_witness_package_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D_mod pt)
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hG : le one G_s ∈ theory D_mod pt)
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
    (hEF : le one ((two * f_cnt) * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * (two * f_cnt) * f_cnt * (m * b_w)) ∈
        theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (hfact_a : le (M_jet * fact (m * b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      ((two * f_cnt) * cn + (two * f_cnt) * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        (two * f_cnt) * (fact L + cp) +
          ((two * f_cnt) * (harmonicLogNumerator M_jet I_prin (fact L) +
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
    (pos_qZ : le one (q_m * (N_bal * B_bal)) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * (N_bal * B_bal)) * F_far * C_m * U_den) ∈ theory D_mod pt)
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
    (mean_lo :
      let Y_log := harmonicLogNumerator M_jet (m * b_w) (fact L)
      le (W_mean + u_fix * y_log + f_cnt * t_log) (f_cnt * Y_log + u_fix * t_log) ∈ theory D_mod pt)
    (level :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (f_cnt * E_s * m * (J_bal + a_w * F_L) + E_s * m * a_w * W_mean + f_cnt * a_w * m * C_per)
        (f_cnt * E_s * m * a_w * Y_log + f_cnt * a_w * E_s * l_pen + f_cnt * a_w * m * G_per +
          num 32 * (f_cnt * E_s * a_w) * A_log) ∈ theory D_mod pt)
    (placement :
      let E_s := two * f_cnt
      let F_L := fact L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (E_s * l_pen + m * G_per) (two * m * W_mean + m * C_per + num 4 * F_L) ∈ theory D_mod pt)
    (gain :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let h := m * B_bal * (N_bal * F_far)
      (q_m * (N_bal * B_bal) * X + b_w * (gn + h * (u_fix * t_log + c_cnt * q_m * cn)) ≐
        b_w * (gp + h * (u_fix * y_log + c_cnt * q_m * (t_log + cp)))) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m (m * b_w) f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      let H_jet := E_s * J_bal + a_w * V_per
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid :
      let E_s := two * f_cnt
      let a_w := m * b_w
      zle (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (hD_den : le one D_den ∈ theory D_mod pt)
    (bfits : h_b.fits ∈ theory D_mod pt)
    (rows_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      let d_err := LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log Y_log
      (m * (c_cnt * H_jet + k * J_bal) + two * c_cnt * m * a_w * d_err + e_sur ≐
        R_diag + E_s * O_branch_hb) ∈ theory D_mod pt)
    (gap_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      (E_s * U_col + Δ_gap ≐ F_far * J_bal) ∈ theory D_mod pt)
    (keep_le : le h_keep e_sur ∈ theory D_mod pt)
    (vol_tests :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      volumeCancellationTests h_b (monus k_col r) r r N_hb base_hb ℓ_hb loss_hb idx_hb
        D_den E_s F_L F_far m a_w k c_cnt H_jet J_bal l_pen Δ_gap ∈ theory D_mod pt)
    (reserve : le (num 11 * r * ℓ_hb + num 4) (r * (C_com * K_err)) ∈ theory D_mod pt)
    (jet_fee :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (round_fee : le (D_den * round_term) (ℓ_hb * fact L) ∈ theory D_mod pt)
    (loss_fee :
      let a_w := m * b_w
      le (D_den * g_places * a_w * (L_base * L_base * L_base)) (ℓ_hb * (Z_den * Z_den * Z_den)) ∈
        theory D_mod pt) :
    let E_s := two * f_cnt
    let a_w := m * b_w
    let F_L := fact L
    let Y_log := harmonicLogNumerator M_jet a_w F_L
    let A_log := harmonicLogNumerator M_jet b_w F_L
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * F_L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s F_L S_wt G_s k
        (P_pow * m * r) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s F_L (P_pow * m) r k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * F_L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * F_L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) ∧
    (meshPriceCheck r D_den one (directionDivisor F_L E_s m q_m) F_L
        Z_den F_far m g_places a_w L_base round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator k_col r)) ∈ theory D_mod pt := by
  have hw_pkg := OrderProgram.balanced_windowed_voronoi_witness_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def) (P_deg := P_deg)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (N_bal := N_bal) (B_bal := B_bal) (W_mean := W_mean) (y_log := y_log) (t_log := t_log) (β := β)
    ord hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid
  have hledger := ipra_fact [hD_den, bfits, count_eq, mean_lo, rows_eq, gap_eq, keep_le,
      vol_tests, reserve, jet_fee, round_fee, loss_fee] =>
    settled_arch_and_finite_meshPriceCheck_of_volume_budget
      h_b k_col r r N_hb base_hb ℓ_hb loss_hb idx_hb D_den f_cnt (fact L) F_far
      m g_places (m * b_w) k c_cnt (harmonicLogNumerator M_jet b_w (fact L)) l_pen L_base Z_den round_term
      (harmonicLogNumerator M_jet (m * b_w) (fact L)) W_mean R_diag O_branch_hb q_m u_fix y_log t_log
      ((two * f_cnt) * harmonicLogNumerator M_jet (fact (m * b_w)) (fact L) + (m * b_w) * V_per)
      (harmonicLogNumerator M_jet (fact (m * b_w)) (fact L)) U_col Δ_gap
      (LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log (harmonicLogNumerator M_jet (m * b_w) (fact L)))
      e_sur h_keep C_com K_err
      hD_den (le_refl r) bfits count_eq (eq_add_of_le mean_lo).eqSymm rows_eq gap_eq keep_le
      vol_tests reserve jet_fee round_fee loss_fee
  exact ⟨hw_pkg.1, hw_pkg.2, hledger⟩

theorem TraceOrder.mesh_ledger_voronoi_witness_package_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hG : le one G_s ∈ theory D_mod pt)
    (hK : le one K_s ∈ theory D_mod pt) (hb1 : le one b_w ∈ theory D_mod pt)
    (hH_sq : le one H_sq ∈ theory D_mod pt) (hF_far : le one F_far ∈ theory D_mod pt)
    (hP_pow : le one P_pow ∈ theory D_mod pt) (hm1 : le one m ∈ theory D_mod pt)
    (hk1 : le one k ∈ theory D_mod pt) (hf1 : le one f_cnt ∈ theory D_mod pt)
    (hX_far : le one X_far ∈ theory D_mod pt) (hD_vol : le one D_vol ∈ theory D_mod pt)
    (hI : le one I_prin ∈ theory D_mod pt) (hD_disc : le one D_disc ∈ theory D_mod pt)
    (hp_lvl : le one p_lvl ∈ theory D_mod pt)
    (huf : le u_fix f_cnt ∈ theory D_mod pt) (hwb : le w_off b_w ∈ theory D_mod pt)
    (hN : le (num 6) N_vor ∈ theory D_mod pt) (hN7 : le (num 7) N_vor ∈ theory D_mod pt)
    (he_v : le one e_v ∈ theory D_mod pt)
    (het : lt e_v t_hor ∈ theory D_mod pt) (hG1 : le one G_grp ∈ theory D_mod pt)
    (hr1 : le one r ∈ theory D_mod pt) (hrv : le r v ∈ theory D_mod pt)
    (hrank_frac : le (rankFactor N_vor b_w * v) ((rankFactor N_vor b_w + one) * r) ∈
      theory D_mod pt)
    (hEF : le one ((two * f_cnt) * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * (two * f_cnt) * f_cnt * (m * b_w)) ∈
        theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (hfact_a : le (M_jet * fact (m * b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      ((two * f_cnt) * cn + (two * f_cnt) * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        (two * f_cnt) * (fact L + cp) +
          ((two * f_cnt) * (harmonicLogNumerator M_jet I_prin (fact L) +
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
    (pos_qZ : le one (q_m * (N_bal * B_bal)) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * (N_bal * B_bal)) * F_far * C_m * U_den) ∈ theory D_mod pt)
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
    (mean_lo :
      let Y_log := harmonicLogNumerator M_jet (m * b_w) (fact L)
      le (W_mean + u_fix * y_log + f_cnt * t_log) (f_cnt * Y_log + u_fix * t_log) ∈ theory D_mod pt)
    (level :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (f_cnt * E_s * m * (J_bal + a_w * F_L) + E_s * m * a_w * W_mean + f_cnt * a_w * m * C_per)
        (f_cnt * E_s * m * a_w * Y_log + f_cnt * a_w * E_s * l_pen + f_cnt * a_w * m * G_per +
          num 32 * (f_cnt * E_s * a_w) * A_log) ∈ theory D_mod pt)
    (placement :
      let E_s := two * f_cnt
      let F_L := fact L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (E_s * l_pen + m * G_per) (two * m * W_mean + m * C_per + num 4 * F_L) ∈ theory D_mod pt)
    (gain :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let h := m * B_bal * (N_bal * F_far)
      (q_m * (N_bal * B_bal) * X + b_w * (gn + h * (u_fix * t_log + c_cnt * q_m * cn)) ≐
        b_w * (gp + h * (u_fix * y_log + c_cnt * q_m * (t_log + cp)))) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r v P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r v K_s V_coeff (two * H_sq) (fact L) P_pow m (m * b_w) f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      let H_jet := E_s * J_bal + a_w * V_per
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid :
      let E_s := two * f_cnt
      let a_w := m * b_w
      zle (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (aux_paid :
      let E_s := two * f_cnt
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt)
    (hD_den : le one D_den ∈ theory D_mod pt)
    (bfits : h_b.fits ∈ theory D_mod pt)
    (rows_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      let d_err := LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log Y_log
      (m * (c_cnt * H_jet + k * J_bal) + two * c_cnt * m * a_w * d_err + e_sur ≐
        R_diag + E_s * O_branch_hb) ∈ theory D_mod pt)
    (gap_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      (E_s * U_col + Δ_gap ≐ F_far * J_bal) ∈ theory D_mod pt)
    (keep_le : le h_keep e_sur ∈ theory D_mod pt)
    (vol_tests :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      volumeCancellationTests h_b (monus k_col r) r v N_hb base_hb ℓ_hb loss_hb idx_hb
        D_den E_s F_L F_far m a_w k c_cnt H_jet J_bal l_pen Δ_gap ∈ theory D_mod pt)
    (reserve : le (num 11 * r * ℓ_hb + num 4) (r * (C_com * K_err)) ∈ theory D_mod pt)
    (jet_fee :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (round_fee : le (D_den * round_term) (ℓ_hb * fact L) ∈ theory D_mod pt)
    (loss_fee :
      let a_w := m * b_w
      le (D_den * g_places * a_w * (L_base * L_base * L_base)) (ℓ_hb * (Z_den * Z_den * Z_den)) ∈
        theory D_mod pt) :
    let E_s := two * f_cnt
    let a_w := m * b_w
    let F_L := fact L
    let Y_log := harmonicLogNumerator M_jet a_w F_L
    let A_log := harmonicLogNumerator M_jet b_w F_L
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * F_L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow v r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s F_L S_wt G_s k
        (P_pow * m * v) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s F_L (P_pow * m) v k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * F_L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * F_L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus v r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) ∧
    (meshPriceCheck r D_den one (directionDivisor F_L E_s m q_m) F_L
        Z_den F_far m g_places a_w L_base round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator k_col r)) ∈ theory D_mod pt :=
  OrderProgram.mesh_ledger_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid
    hD_den bfits rows_eq gap_eq keep_le vol_tests reserve jet_fee round_fee loss_fee

theorem TraceOrder.balanced_mesh_ledger_voronoi_witness_package_model (c : PTm 1)
    (hidx : Supported (theory D_mod pt) (fun Γ => IndexData Γ A c))
    (hB : le one B ∈ theory D_mod pt) (hBM : le (B * M) L ∈ theory D_mod pt)
    (hG : le one G_s ∈ theory D_mod pt)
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
    (hEF : le one ((two * f_cnt) * fact L) ∈ theory D_mod pt) (pad : le (num 3) Z_pad ∈ theory D_mod pt)
    (pos : le one (P_pow * fact L) ∈ theory D_mod pt)
    (unit_pos_prod :
      let R_src := sourceScale b_w M_src m
      le one ((G_s * (num 64 * R_src)) * P_pow * (two * f_cnt) * f_cnt * (m * b_w)) ∈
        theory D_mod pt)
    (power : (P_pow ≐ k * F_far) ∈ theory D_mod pt)
    (count : le c_cnt f_cnt ∈ theory D_mod pt)
    (hell : lt ell M ∈ theory D_mod pt)
    (hr_prec : le one r_prec ∈ theory D_mod pt) (hkr : le k r_prec ∈ theory D_mod pt)
    (hp_ge : le r_prec p_exp ∈ theory D_mod pt)
    (hmesh_jet : le r_prec M_jet ∈ theory D_mod pt)
    (h384 : le (num 384 * k) b_w ∈ theory D_mod pt)
    (hlen12 : le (num 12) (strictBinaryLength b_w) ∈ theory D_mod pt)
    (hj_pi : le (precision p_exp) i_pi ∈ theory D_mod pt)
    (fb : le (M_jet * succ (fact b_w)) L ∈ theory D_mod pt)
    (hfact_a : le (M_jet * fact (m * b_w)) L ∈ theory D_mod pt)
    (fi : le (M_jet * succ I_prin) L ∈ theory D_mod pt)
    (fd : le (M_jet * succ D_disc) L ∈ theory D_mod pt)
    (fp : le (M_jet * succ p_lvl) L ∈ theory D_mod pt)
    (fP : le (M_jet * succ (numerator (precision p_exp))) L ∈ theory D_mod pt)
    (fQ : le (M_jet * succ (denominator (precision p_exp))) L ∈ theory D_mod pt)
    (paid_harm :
      ((two * f_cnt) * cn + (two * f_cnt) * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L) + V_per ≐
        (two * f_cnt) * (fact L + cp) +
          ((two * f_cnt) * (harmonicLogNumerator M_jet I_prin (fact L) +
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
    (pos_qZ : le one (q_m * (N_bal * B_bal)) ∈ theory D_mod pt)
    (scale : (K_s * b_w ≐ H_mesh * (q_m * (N_bal * B_bal)) * F_far * C_m * U_den) ∈ theory D_mod pt)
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
    (mean_lo :
      let Y_log := harmonicLogNumerator M_jet (m * b_w) (fact L)
      le (W_mean + u_fix * y_log + f_cnt * t_log) (f_cnt * Y_log + u_fix * t_log) ∈ theory D_mod pt)
    (level :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (f_cnt * E_s * m * (J_bal + a_w * F_L) + E_s * m * a_w * W_mean + f_cnt * a_w * m * C_per)
        (f_cnt * E_s * m * a_w * Y_log + f_cnt * a_w * E_s * l_pen + f_cnt * a_w * m * G_per +
          num 32 * (f_cnt * E_s * a_w) * A_log) ∈ theory D_mod pt)
    (placement :
      let E_s := two * f_cnt
      let F_L := fact L
      let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
      let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
          harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
        harmonicLogNumerator M_jet D_disc F_L
      le (E_s * l_pen + m * G_per) (two * m * W_mean + m * C_per + num 4 * F_L) ∈ theory D_mod pt)
    (gain :
      let X := ap2 (sumF (principalBody * column B L)) M (var 0)
      let h := m * B_bal * (N_bal * F_far)
      (q_m * (N_bal * B_bal) * X + b_w * (gn + h * (u_fix * t_log + c_cnt * q_m * cn)) ≐
        b_w * (gp + h * (u_fix * y_log + c_cnt * q_m * (t_log + cp)))) ∈ theory D_mod pt)
    (scalar_lo :
      let R_src := sourceScale b_w M_src m
      let Q_cost := sourceCost b_w M_src m (f_cnt * m * b_w) (f_cnt * x_cut * b_w)
      let V_coeff := G_s * (num 64 * R_src)
      let δ₀ := voronoiRetainedLower (two * H_sq) r r P_pow k R_rank t_steps ell a_level
        c₁ c₂ c₄ B L M N_vor t_hor z_H z_U lossBody f_H f_U
      le (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * T_s +
          (V_coeff * (two * H_sq) * P_pow * fact L * r) * w_loss)
        (num 3 * (V_coeff * (two * H_sq) * P_pow * fact L * r) * W_s +
          num 3 * allowanceGeneral r r K_s V_coeff (two * H_sq) (fact L) P_pow m (m * b_w) f_cnt G_s Q_cost δ₀) ∈
        theory D_mod pt)
    (lower_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      let H_jet := E_s * J_bal + a_w * V_per
      let v_off := monus f_cnt u_fix
      let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
      le (m * (c_cnt * H_jet + k * J_jet)) Z_diag ∈ theory D_mod pt)
    (logs_base : le (num 16 * fact L) A_base ∈ theory D_mod pt)
    (col_paid :
      let E_s := two * f_cnt
      let a_w := m * b_w
      zle (ZT.ofNat K_s * (ZT.ofNat (Z_diag + E_s * (O_branch + sourceAllowance20 f_cnt a_w A_base)) -
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt)
    (hD_den : le one D_den ∈ theory D_mod pt)
    (bfits : h_b.fits ∈ theory D_mod pt)
    (rows_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let Y_log := harmonicLogNumerator M_jet a_w F_L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      let d_err := LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log Y_log
      (m * (c_cnt * H_jet + k * J_bal) + two * c_cnt * m * a_w * d_err + e_sur ≐
        R_diag + E_s * O_branch_hb) ∈ theory D_mod pt)
    (gap_eq :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let J_bal := harmonicLogNumerator M_jet (fact a_w) (fact L)
      (E_s * U_col + Δ_gap ≐ F_far * J_bal) ∈ theory D_mod pt)
    (keep_le : le h_keep e_sur ∈ theory D_mod pt)
    (vol_tests :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let H_jet := E_s * J_bal + a_w * V_per
      volumeCancellationTests h_b (monus k_col r) r r N_hb base_hb ℓ_hb loss_hb idx_hb
        D_den E_s F_L F_far m a_w k c_cnt H_jet J_bal l_pen Δ_gap ∈ theory D_mod pt)
    (reserve : le (num 11 * r * ℓ_hb + num 4) (r * (C_com * K_err)) ∈ theory D_mod pt)
    (jet_fee :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (round_fee : le (D_den * round_term) (ℓ_hb * fact L) ∈ theory D_mod pt)
    (loss_fee :
      let a_w := m * b_w
      le (D_den * g_places * a_w * (L_base * L_base * L_base)) (ℓ_hb * (Z_den * Z_den * Z_den)) ∈
        theory D_mod pt) :
    let E_s := two * f_cnt
    let a_w := m * b_w
    let F_L := fact L
    let Y_log := harmonicLogNumerator M_jet a_w F_L
    let A_log := harmonicLogNumerator M_jet b_w F_L
    let v_off := monus f_cnt u_fix
    let S_wt := u_fix * b_w + v_off * w_off
    let J_jet := u_fix * scaledJet M_jet L E_s V_per b_w + v_off * scaledJet M_jet L E_s V_per w_off
    let U_jet := directJetDenominator b_w w_off u_fix f_cnt E_s I_prin D_disc (piDen i_pi)
    let V_jet := directJetNumerator E_s S_wt (piNum i_pi)
    let C_src := f_cnt * m * b_w
    let K_src := f_cnt * x_cut * b_w
    let Q_cost := sourceCost b_w M_src m C_src K_src
    let R_src := sourceScale b_w M_src m
    let T_scale := X_far * E_s * F_L
    let W_arch := archAllowance T_scale f_cnt m b_w
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b_w (fact L_vol)) (fact L_vol) B_vol m k
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_ord (var 0) M) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E_s F_L S_wt G_s k
        (P_pow * m * r) γ W_arch c_center ⋏
      harmonicVolumeTest y D_vol P_deg X_far E_s F_L (P_pow * m) r k γ W_arch J_jet ⋏
      gramCrossComparison g K_s fr ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K_s fr ⋏
      zle (ZT.ofNat (E_s * F_L) * (fr + ZT.ofNat (P_pow * r)))
        (ZT.ofNat (P_pow * r) * N_col +
          ZT.ofNat (E_s * F_L) * (ZT.ofNat P_pow * (ZT.ofNat (r * Z_pad) + ZT.ofNat (monus r r) * β)))) ∈
      theory D_mod pt ∧
    (∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody charge g y p ∈ theory D_mod pt) ∧
    (meshPriceCheck r D_den one (directionDivisor F_L E_s m q_m) F_L
        Z_den F_far m g_places a_w L_base round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator k_col r)) ∈ theory D_mod pt :=
  OrderProgram.balanced_mesh_ledger_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid
    hD_den bfits rows_eq gap_eq keep_le vol_tests reserve jet_fee round_fee loss_fee

#print axioms settled_arch_and_finite_meshPriceCheck_of_volume_budget
#print axioms OrderProgram.mesh_ledger_voronoi_witness_package_model
#print axioms OrderProgram.balanced_mesh_ledger_voronoi_witness_package_model
#print axioms TraceOrder.mesh_ledger_voronoi_witness_package_model
#print axioms TraceOrder.balanced_mesh_ledger_voronoi_witness_package_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
