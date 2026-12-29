import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiMeshLedgerPackage
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SignedPlaceReadingAndTransfer
import IPRADerivations.Foundations.VolumeDiagramAndHeckeReserve

/-! # General-rank `(r, v)` Voronoi witness packages with projected Hecke geometry

Unites `VolumeDiagramAndHeckeReserve`, `SignedPlaceReadingAndTransfer`, and
`GeneralRankVoronoiMeshLedgerPackage` into zero-`GRH` end-to-end theorems
outside `GRH/`:
1. `settled_projected_hecke_geometry_of_arch_and_diagram`: arbitrary-arity
   `Prf PRAAx` theorem building `b := exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol`,
   discharging `b.fits`, finite exact fee checks, `volumeCancellationTests` from
   a projected diagram covolume bound and height caps, the settled `meshPriceCheck`
   and padded `GramRates` bounds, the Hecke denominator reserve bound, and the
   signed-place `lowerVolume` bound via `place_transfer` -> `placeCeiling_fixed`
   -> `lowerVolume_of_signed_bounds`.
2. `OrderProgram.projected_hecke_voronoi_witness_package_model` and
   `OrderProgram.balanced_projected_hecke_voronoi_witness_package_model`.
3. `TraceOrder.projected_hecke_voronoi_witness_package_model` and
   `TraceOrder.balanced_projected_hecke_voronoi_witness_package_model`. -/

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
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget (endpointsPaidGeneral)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
  (leastSampleOrders localSampleTest)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison (gramCrossComparison)
open LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates)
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
open LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (ArchRates exactFeeAt exactFeeBudget exactFeeBudget_fits_and_paid
   lowerVolume_of_signed_bounds placeCeilingBottom placeCeiling_fixed placeDebit
   placeMesh placePrior place_transfer signedArchimedean signedSupport)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget (sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog (support)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (traceToOrderProgram)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (completionHeightDifference directionCredit directionDivisor meshPriceCheck)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets (lowerVolume rankFactor)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.Foundations.VolumeDiagramAndHeckeReserve
  (hecke_arch_paid_of_digits hecke_rank_bounds hecke_small_reserve hecke_total_paid
   volumeCancellationTests_of_diagram_and_heights)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Combined exact-fee, diagram, Hecke-reserve, and signed-place theorem
-- ============================================================================

/-- Constructs `b := exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol`,
discharges `b.fits` and finite fee bounds, builds `volumeCancellationTests` from
a projected diagram covolume bound and height caps, settles the mesh-price ledger
and padded `GramRates` bounds, pays the Hecke denominator reserve, and derives
the signed-place `lowerVolume` bound via mesh transfer and computable ceilings. -/
theorem settled_projected_hecke_geometry_of_arch_and_diagram
    {n : ℕ} {Γ : List (Fm PTm n)}
    (a_arch : ArchRates n) (W_idx W_gam W_vol : ZT n) (clearing : PTm n)
    (k_col r v N_far base ℓ loss idx D_den f_cnt F_lvl S_far : PTm n)
    (m_lift g_places a_w k_rank c_cnt A_log P_log L_base Z_den round_term : PTm n)
    (Y_log W_mean R_diag O_branch q_tot u_fix X_log T_log H_jet J_rows U_col Δ_gap d_err e_sur h_keep : PTm n)
    (C_com K_err O_proj S_allow X_proj : PTm n)
    (x_hk b_hk j_hk Z_hk J_hk w_hk β_hk : PTm n)
    (x_sp T_sp C₀_sp S_sp m_sp D_sp N_sp K_sp E_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp : PTm n)
    (v_sp : ZT n)
    (hc : Γ ⊢[PRAAx] le one clearing)
    (hF : Γ ⊢[PRAAx] le one F_lvl)
    (hD : Γ ⊢[PRAAx] le one D_den)
    (hrv : Γ ⊢[PRAAx] le r v)
    (count_eq : Γ ⊢[PRAAx] f_cnt ≐ c_cnt * q_tot)
    (mean_eq : Γ ⊢[PRAAx] W_mean + u_fix * X_log + f_cnt * T_log + d_err ≐ f_cnt * Y_log + u_fix * T_log)
    (rows_eq : Γ ⊢[PRAAx] m_lift * (c_cnt * H_jet + k_rank * J_rows) +
      two * c_cnt * m_lift * a_w * d_err + e_sur ≐ R_diag + (two * f_cnt) * O_branch)
    (gap_eq : Γ ⊢[PRAAx] (two * f_cnt) * U_col + Δ_gap ≐ S_far * J_rows)
    (keep_le : Γ ⊢[PRAAx] le h_keep e_sur)
    (rows_diag : Γ ⊢[PRAAx] le (F_lvl * F_lvl * (R_diag + (two * f_cnt) * (O_proj + S_allow + F_lvl * (X_proj + two))))
      (F_lvl * F_lvl * (m_lift * (c_cnt * H_jet + k_rank * J_rows)) + (two * f_cnt) * f_cnt * a_w * pw A_log (num 3)))
    (tight_diag : Γ ⊢[PRAAx] le (D_den * f_cnt * a_w * pw A_log (num 3)) (two * ℓ * (F_lvl * F_lvl * F_lvl)))
    (paid_diag : Γ ⊢[PRAAx] zle (ZT.ofNat ((two * f_cnt) * F_lvl) * a_arch.covolume)
      (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + (two * f_cnt) * (O_proj + F_lvl * X_proj)) - ZT.ofNat ((two * f_cnt) * a_w * c_cnt * P_log))))
    (long_vol : Γ ⊢[PRAAx] zle (ZT.ofNat (S_far * (two * f_cnt) * F_lvl) * (exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol).volume +
        ZT.ofNat (D_den * v * m_lift * k_rank * Δ_gap))
      (ZT.ofNat (S_far * (two * f_cnt) * F_lvl * v * (ℓ + loss))))
    (idx_le : Γ ⊢[PRAAx] zle (exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol).index (ZT.ofNat idx))
    (width_col : Γ ⊢[PRAAx] le k_col v)
    (norm_short : Γ ⊢[PRAAx] zle a_arch.short (ZT.ofNat (rankFactor N_far base * ℓ)))
    (height_gam : Γ ⊢[PRAAx] zle (exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol).gamma (ZT.ofNat ℓ))
    (reserve : Γ ⊢[PRAAx] le (num 11 * r * ℓ + num 4) (r * (C_com * K_err)))
    (jet_fee : Γ ⊢[PRAAx] le (D_den * f_cnt * a_w * pw A_log (num 3)) (num 8 * ℓ * (F_lvl * F_lvl * F_lvl)))
    (round_fee : Γ ⊢[PRAAx] le (D_den * round_term) (ℓ * F_lvl))
    (loss_fee : Γ ⊢[PRAAx] le (D_den * g_places * a_w * (L_base * L_base * L_base))
      (ℓ * (Z_den * Z_den * Z_den)))
    -- Hecke denominator reserve inputs
    (hx_hk : Γ ⊢[PRAAx] le (num 4) x_hk)
    (hm_hk : Γ ⊢[PRAAx] le m_lift x_hk)
    (hr_hk : Γ ⊢[PRAAx] le (pw x_hk (num 5)) r)
    (hf_hk : Γ ⊢[PRAAx] le one f_cnt)
    (hmsq_hk : Γ ⊢[PRAAx] le (m_lift * m_lift) (num 4 * x_hk))
    (hb_hk : Γ ⊢[PRAAx] le one b_hk)
    (hN_hk : Γ ⊢[PRAAx] le N_far b_hk)
    (hcol_hk : Γ ⊢[PRAAx] le (D_den * (num 100 * f_cnt * (x_hk * b_hk))) ℓ)
    (hz_hk : Γ ⊢[PRAAx] le one Z_hk)
    (hJ_hk : Γ ⊢[PRAAx] le (num 100 * Z_hk) J_hk)
    (hdig_hk : Γ ⊢[PRAAx] le (j_hk * Z_hk) (num 3 * J_hk))
    (hscale_hk : Γ ⊢[PRAAx] D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ * (Z_hk * Z_hk * Z_hk))
    (hcost_hk : Γ ⊢[PRAAx] le (D_den * m_lift * monus (succ r) m_lift * β_hk) (F_lvl * ℓ))
    (hroom_hk : Γ ⊢[PRAAx] le (num 100 * ℓ) w_hk)
    -- Signed-place transfer & ceiling inputs
    (hm_sp : Γ ⊢[PRAAx] le one m_sp)
    (hS_sp : Γ ⊢[PRAAx] le one S_sp)
    (hD_sp : Γ ⊢[PRAAx] le one D_sp)
    (hN_sp : Γ ⊢[PRAAx] le one N_sp)
    (he_sp : Γ ⊢[PRAAx] le two err_sp)
    (hx_sp : Γ ⊢[PRAAx] LeanProofs.IPRA.Analysis.RationalPrimeValuation.nonzero x_sp)
    (hsup_sp : Γ ⊢[PRAAx] support T_sp (signedSupport x_sp S_sp C₀_sp) N_sp K_sp)
    (hdeb_sp : Γ ⊢[PRAAx] le (placeDebit T_sp (signedSupport x_sp S_sp C₀_sp) D_sp) (E_sp * N_sp))
    (hpri_sp : Γ ⊢[PRAAx] placePrior T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp N_sp K_sp E_sp v_sp
      (completionHeightDifference N_far base ℓ r v H_sp loss vp_sp vm_sp gp_sp gm_sp idx))
    (hplaces_sp : Γ ⊢[PRAAx] signedBounds T_sp (signedSupport x_sp S_sp C₀_sp) x_sp S_sp m_sp)
    (hcap_sp : Γ ⊢[PRAAx] signedArchimedean x_sp S_sp
      (LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer.placeCeilingTop D_sp m_sp v_sp)
      (placeCeilingBottom D_sp m_sp v_sp))
    (hrank_sp : Γ ⊢[PRAAx] le (rankFactor N_far base * v) ((rankFactor N_far base + one) * r))
    (hlvl_sp : Γ ⊢[PRAAx] le ℓ loss)
    (hidx_sp : Γ ⊢[PRAAx] le idx (num 3 * v * loss)) :
    let b := exactFeeBudget a_arch D_den clearing F_lvl W_idx W_gam W_vol
    let u := monus k_col r
    let E := two * f_cnt
    let t := completionHeightDifference N_far base ℓ r v zero loss
      (two * (r * ℓ) + r * C_com * K_err) zero zero zero idx
    let z := LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates b D_den u
    let k_hk := monus (succ r) m_lift
    let A_hk := F_lvl * f_cnt * m_lift * b_hk * (j_hk * j_hk)
    Γ ⊢[PRAAx]
      meshPriceCheck r D_den one (directionDivisor F_lvl E m_lift q_tot) F_lvl
        Z_den S_far m_lift g_places a_w L_base round_term
        (b.padded.arch u + b.padded.finite u) t
        (directionCredit F_lvl f_cnt E m_lift a_w k_rank c_cnt A_log P_log Y_log W_mean
          R_diag O_branch q_tot u_fix X_log T_log S_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator k_col r * bottom D_den (b.padded.arch u))
        (top D_den (b.padded.arch u) * z.denominator k_col r) ⋏
      (b.fits ⋏ exactFeeAt D_den clearing F_lvl W_idx b.index ⋏
        exactFeeAt D_den clearing F_lvl W_gam b.gammaFinite ⋏
        exactFeeAt D_den clearing F_lvl W_vol b.volumeFinite) ⋏
      le (D_den * m_lift * (num 3 * A_hk + r * β_hk + (num 10 * m_lift * N_far * F_lvl + k_hk * (num 6 * β_hk))))
        (F_lvl * w_hk) ⋏
      lowerVolume r v H_sp loss vp_sp vm_sp gp_sp gm_sp err_sp := by
  intro b u E t z k_hk A_hk
  have hfees := exactFeeBudget_fits_and_paid a_arch D_den clearing F_lvl W_idx W_gam W_vol hc hF
  have hvol := volumeCancellationTests_of_diagram_and_heights b
    k_col r v N_far base ℓ loss idx D_den E F_lvl S_far m_lift a_w k_rank c_cnt H_jet J_rows P_log Δ_gap
    R_diag O_proj f_cnt A_log S_allow X_proj
    hF rows_diag tight_diag paid_diag long_vol idx_le width_col norm_short height_gam
  have hledger := settled_arch_and_finite_meshPriceCheck_of_volume_budget
    b k_col r v N_far base ℓ loss idx D_den f_cnt F_lvl S_far
    m_lift g_places a_w k_rank c_cnt A_log P_log L_base Z_den round_term
    Y_log W_mean R_diag O_branch q_tot u_fix X_log T_log H_jet J_rows U_col Δ_gap d_err e_sur h_keep
    C_com K_err
    hD hrv hfees.andE₁ count_eq mean_eq rows_eq gap_eq keep_le hvol reserve jet_fee round_fee loss_fee
  have hrank_hk := hecke_rank_bounds x_hk m_lift r hx_hk hm_hk hr_hk
  have hsmall_hk := hecke_small_reserve D_den F_lvl f_cnt m_lift x_hk b_hk N_far ℓ
    hD hf_hk (le_trans (Common.one_le_succ (num 3)) hx_hk) hmsq_hk hb_hk hN_hk hcol_hk
  have harch_hk := hecke_arch_paid_of_digits D_den F_lvl f_cnt m_lift x_hk b_hk j_hk Z_hk J_hk ℓ
    hmsq_hk hz_hk hJ_hk hdig_hk hscale_hk
  have hhecke := hecke_total_paid D_den F_lvl m_lift r k_hk A_hk N_far ℓ w_hk β_hk
    hrank_hk.andE₂ hcost_hk harch_hk hsmall_hk.andE₂ hroom_hk
  have hbal := place_transfer T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp m_sp N_sp K_sp E_sp v_sp _
    hD_sp hm_sp hN_sp hsup_sp hdeb_sp hpri_sp
  have hceil := placeCeiling_fixed T_sp (signedSupport x_sp S_sp C₀_sp) S_sp m_sp D_sp v_sp _ hD_sp hbal
  have hlow := lowerVolume_of_signed_bounds x_sp T_sp C₀_sp S_sp m_sp _ _ D_sp _
    N_far base ℓ r v H_sp loss vp_sp vm_sp gp_sp gm_sp idx err_sp
    hm_sp hS_sp hceil.andE₁ hD_sp he_sp hx_sp hplaces_sp hcap_sp hceil.andE₂
    hrv hrank_sp hlvl_sp hidx_sp
  exact .andI hledger.andE₁ (.andI hledger.andE₂.andE₁ (.andI hledger.andE₂.andE₂ (.andI hfees (.andI hhecke hlow))))


-- ============================================================================
-- Section 2: Combined `OrderProgram` and `TraceOrder` projected Hecke packages
-- ============================================================================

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
variable {k_col N_hb base_hb ℓ_hb loss_hb idx_hb D_den g_places L_base Z_den round_term : PTm 1}
variable {R_diag O_branch_hb U_col Δ_gap e_sur h_keep C_com K_err : PTm 1}

variable {a_arch : ArchRates 1} {W_idx W_gam W_vol : ZT 1} {clearing : PTm 1}
variable {O_proj S_allow X_proj x_hk b_hk j_hk Z_hk J_hk w_hk β_hk : PTm 1}
variable {x_sp T_sp C₀_sp S_sp m_sp D_sp N_sp K_sp E_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp : PTm 1}
variable {v_sp : ZT 1}

theorem OrderProgram.projected_hecke_voronoi_witness_package_model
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
        theory D_mod pt)
    (hc : le one clearing ∈ theory D_mod pt)
    (hF_lvl : le one (fact L) ∈ theory D_mod pt)
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
    (tight_diag :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (two * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (paid_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      zle (ZT.ofNat (E_s * F_L) * a_arch.covolume)
        (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + E_s * (O_proj + F_L * X_proj)) - ZT.ofNat (E_s * a_w * c_cnt * l_pen))) ∈
        theory D_mod pt)
    (long_vol :
      let E_s := two * f_cnt
      let F_L := fact L
      let b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * v * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * v * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le k_col v ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) x_hk ∈ theory D_mod pt)
    (hm_hk : le m x_hk ∈ theory D_mod pt)
    (hr_hk : le (pw x_hk (num 5)) r ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * x_hk) ∈ theory D_mod pt)
    (hb_hk : le one b_hk ∈ theory D_mod pt)
    (hN_hk : le N_hb b_hk ∈ theory D_mod pt)
    (hcol_hk : le (D_den * (num 100 * f_cnt * (x_hk * b_hk))) ℓ_hb ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one m_sp ∈ theory D_mod pt)
    (hS_sp : le one S_sp ∈ theory D_mod pt)
    (hD_sp : le one D_sp ∈ theory D_mod pt)
    (hN_sp : le one N_sp ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hx_sp : nonzero x_sp ∈ theory D_mod pt)
    (hsup_sp : support T_sp (signedSupport x_sp S_sp C₀_sp) N_sp K_sp ∈ theory D_mod pt)
    (hdeb_sp : le (placeDebit T_sp (signedSupport x_sp S_sp C₀_sp) D_sp) (E_sp * N_sp) ∈ theory D_mod pt)
    (hpri_sp : placePrior T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp N_sp K_sp E_sp v_sp
      (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ∈ theory D_mod pt)
    (hplaces_sp : signedBounds T_sp (signedSupport x_sp S_sp C₀_sp) x_sp S_sp m_sp ∈ theory D_mod pt)
    (hcap_sp : signedArchimedean x_sp S_sp
      (LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer.placeCeilingTop D_sp m_sp v_sp)
      (placeCeilingBottom D_sp m_sp v_sp) ∈ theory D_mod pt)
    (hrank_sp : le (rankFactor N_hb base_hb * v) ((rankFactor N_hb base_hb + one) * r) ∈ theory D_mod pt)
    (hlvl_sp : le ℓ_hb loss_hb ∈ theory D_mod pt)
    (hidx_sp : le idx_hb (num 3 * v * loss_hb) ∈ theory D_mod pt) :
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
    let h_b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_hk * (j_hk * j_hk)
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
        (top D_den (h_b.padded.arch u) * z.denominator k_col r) ⋏
      (h_b.fits ⋏ exactFeeAt D_den clearing F_L W_idx h_b.index ⋏
        exactFeeAt D_den clearing F_L W_gam h_b.gammaFinite ⋏
        exactFeeAt D_den clearing F_L W_vol h_b.volumeFinite) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp) ∈ theory D_mod pt := by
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
  have hproj := ipra_fact [hc, hF_lvl, hD_den, hrv, count_eq, mean_lo, rows_eq, gap_eq, keep_le,
      rows_diag, tight_diag, paid_diag, long_vol, idx_le, width_col, norm_short, height_gam,
      reserve, jet_fee, round_fee, loss_fee,
      hx_hk, hm_hk, hr_hk, hf1, hmsq_hk, hb_hk, hN_hk, hcol_hk, hz_hk, hJ_hk, hdig_hk, hscale_hk, hcost_hk, hroom_hk,
      hm_sp, hS_sp, hD_sp, hN_sp, he_sp, hx_sp, hsup_sp, hdeb_sp, hpri_sp, hplaces_sp, hcap_sp, hrank_sp, hlvl_sp, hidx_sp] =>
    settled_projected_hecke_geometry_of_arch_and_diagram
      a_arch W_idx W_gam W_vol clearing
      k_col r v N_hb base_hb ℓ_hb loss_hb idx_hb D_den f_cnt (fact L) F_far
      m g_places (m * b_w) k c_cnt (harmonicLogNumerator M_jet b_w (fact L)) l_pen L_base Z_den round_term
      (harmonicLogNumerator M_jet (m * b_w) (fact L)) W_mean R_diag O_branch_hb q_m u_fix y_log t_log
      ((two * f_cnt) * harmonicLogNumerator M_jet (fact (m * b_w)) (fact L) + (m * b_w) * V_per)
      (harmonicLogNumerator M_jet (fact (m * b_w)) (fact L)) U_col Δ_gap
      (LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log (harmonicLogNumerator M_jet (m * b_w) (fact L)))
      e_sur h_keep C_com K_err O_proj S_allow X_proj
      x_hk b_hk j_hk Z_hk J_hk w_hk β_hk
      x_sp T_sp C₀_sp S_sp m_sp D_sp N_sp K_sp E_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp v_sp
      hc hF_lvl hD_den hrv count_eq (eq_add_of_le mean_lo).eqSymm rows_eq gap_eq keep_le
      rows_diag tight_diag paid_diag long_vol idx_le width_col norm_short height_gam
      reserve jet_fee round_fee loss_fee
      hx_hk hm_hk hr_hk hf1 hmsq_hk hb_hk hN_hk hcol_hk hz_hk hJ_hk hdig_hk hscale_hk hcost_hk hroom_hk
      hm_sp hS_sp hD_sp hN_sp he_sp hx_sp hsup_sp hdeb_sp hpri_sp hplaces_sp hcap_sp hrank_sp hlvl_sp hidx_sp
  exact ⟨hw_pkg.1, hw_pkg.2, hproj⟩

theorem OrderProgram.balanced_projected_hecke_voronoi_witness_package_model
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
        theory D_mod pt)
    (hc : le one clearing ∈ theory D_mod pt)
    (hF_lvl : le one (fact L) ∈ theory D_mod pt)
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
    (tight_diag :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (two * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (paid_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      zle (ZT.ofNat (E_s * F_L) * a_arch.covolume)
        (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + E_s * (O_proj + F_L * X_proj)) - ZT.ofNat (E_s * a_w * c_cnt * l_pen))) ∈
        theory D_mod pt)
    (long_vol :
      let E_s := two * f_cnt
      let F_L := fact L
      let b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * r * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * r * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le k_col r ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) x_hk ∈ theory D_mod pt)
    (hm_hk : le m x_hk ∈ theory D_mod pt)
    (hr_hk : le (pw x_hk (num 5)) r ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * x_hk) ∈ theory D_mod pt)
    (hb_hk : le one b_hk ∈ theory D_mod pt)
    (hN_hk : le N_hb b_hk ∈ theory D_mod pt)
    (hcol_hk : le (D_den * (num 100 * f_cnt * (x_hk * b_hk))) ℓ_hb ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one m_sp ∈ theory D_mod pt)
    (hS_sp : le one S_sp ∈ theory D_mod pt)
    (hD_sp : le one D_sp ∈ theory D_mod pt)
    (hN_sp : le one N_sp ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hx_sp : nonzero x_sp ∈ theory D_mod pt)
    (hsup_sp : support T_sp (signedSupport x_sp S_sp C₀_sp) N_sp K_sp ∈ theory D_mod pt)
    (hdeb_sp : le (placeDebit T_sp (signedSupport x_sp S_sp C₀_sp) D_sp) (E_sp * N_sp) ∈ theory D_mod pt)
    (hpri_sp : placePrior T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp N_sp K_sp E_sp v_sp
      (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ∈ theory D_mod pt)
    (hplaces_sp : signedBounds T_sp (signedSupport x_sp S_sp C₀_sp) x_sp S_sp m_sp ∈ theory D_mod pt)
    (hcap_sp : signedArchimedean x_sp S_sp
      (LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer.placeCeilingTop D_sp m_sp v_sp)
      (placeCeilingBottom D_sp m_sp v_sp) ∈ theory D_mod pt)
    (hrank_sp : le (rankFactor N_hb base_hb * r) ((rankFactor N_hb base_hb + one) * r) ∈ theory D_mod pt)
    (hlvl_sp : le ℓ_hb loss_hb ∈ theory D_mod pt)
    (hidx_sp : le idx_hb (num 3 * r * loss_hb) ∈ theory D_mod pt) :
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
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let h_b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_hk * (j_hk * j_hk)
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
        (top D_den (h_b.padded.arch u) * z.denominator k_col r) ⋏
      (h_b.fits ⋏ exactFeeAt D_den clearing F_L W_idx h_b.index ⋏
        exactFeeAt D_den clearing F_L W_gam h_b.gammaFinite ⋏
        exactFeeAt D_den clearing F_L W_vol h_b.volumeFinite) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp) ∈ theory D_mod pt := by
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
  have hproj := ipra_fact [hc, hF_lvl, hD_den, count_eq, mean_lo, rows_eq, gap_eq, keep_le,
      rows_diag, tight_diag, paid_diag, long_vol, idx_le, width_col, norm_short, height_gam,
      reserve, jet_fee, round_fee, loss_fee,
      hx_hk, hm_hk, hr_hk, hf1, hmsq_hk, hb_hk, hN_hk, hcol_hk, hz_hk, hJ_hk, hdig_hk, hscale_hk, hcost_hk, hroom_hk,
      hm_sp, hS_sp, hD_sp, hN_sp, he_sp, hx_sp, hsup_sp, hdeb_sp, hpri_sp, hplaces_sp, hcap_sp, hrank_sp, hlvl_sp, hidx_sp] =>
    settled_projected_hecke_geometry_of_arch_and_diagram
      a_arch W_idx W_gam W_vol clearing
      k_col r r N_hb base_hb ℓ_hb loss_hb idx_hb D_den f_cnt (fact L) F_far
      m g_places (m * b_w) k c_cnt (harmonicLogNumerator M_jet b_w (fact L)) l_pen L_base Z_den round_term
      (harmonicLogNumerator M_jet (m * b_w) (fact L)) W_mean R_diag O_branch_hb q_m u_fix y_log t_log
      ((two * f_cnt) * harmonicLogNumerator M_jet (fact (m * b_w)) (fact L) + (m * b_w) * V_per)
      (harmonicLogNumerator M_jet (fact (m * b_w)) (fact L)) U_col Δ_gap
      (LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance.meanDefect
        f_cnt u_fix W_mean y_log t_log (harmonicLogNumerator M_jet (m * b_w) (fact L)))
      e_sur h_keep C_com K_err O_proj S_allow X_proj
      x_hk b_hk j_hk Z_hk J_hk w_hk β_hk
      x_sp T_sp C₀_sp S_sp m_sp D_sp N_sp K_sp E_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp v_sp
      hc hF_lvl hD_den (le_refl r) count_eq (eq_add_of_le mean_lo).eqSymm rows_eq gap_eq keep_le
      rows_diag tight_diag paid_diag long_vol idx_le width_col norm_short height_gam
      reserve jet_fee round_fee loss_fee
      hx_hk hm_hk hr_hk hf1 hmsq_hk hb_hk hN_hk hcol_hk hz_hk hJ_hk hdig_hk hscale_hk hcost_hk hroom_hk
      hm_sp hS_sp hD_sp hN_sp he_sp hx_sp hsup_sp hdeb_sp hpri_sp hplaces_sp hcap_sp hrank_sp hlvl_sp hidx_sp
  exact ⟨hw_pkg.1, hw_pkg.2, hproj⟩

theorem TraceOrder.projected_hecke_voronoi_witness_package_model (c : PTm 1)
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
        theory D_mod pt)
    (hc : le one clearing ∈ theory D_mod pt)
    (hF_lvl : le one (fact L) ∈ theory D_mod pt)
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
    (tight_diag :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (two * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (paid_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      zle (ZT.ofNat (E_s * F_L) * a_arch.covolume)
        (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + E_s * (O_proj + F_L * X_proj)) - ZT.ofNat (E_s * a_w * c_cnt * l_pen))) ∈
        theory D_mod pt)
    (long_vol :
      let E_s := two * f_cnt
      let F_L := fact L
      let b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * v * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * v * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le k_col v ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) x_hk ∈ theory D_mod pt)
    (hm_hk : le m x_hk ∈ theory D_mod pt)
    (hr_hk : le (pw x_hk (num 5)) r ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * x_hk) ∈ theory D_mod pt)
    (hb_hk : le one b_hk ∈ theory D_mod pt)
    (hN_hk : le N_hb b_hk ∈ theory D_mod pt)
    (hcol_hk : le (D_den * (num 100 * f_cnt * (x_hk * b_hk))) ℓ_hb ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one m_sp ∈ theory D_mod pt)
    (hS_sp : le one S_sp ∈ theory D_mod pt)
    (hD_sp : le one D_sp ∈ theory D_mod pt)
    (hN_sp : le one N_sp ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hx_sp : nonzero x_sp ∈ theory D_mod pt)
    (hsup_sp : support T_sp (signedSupport x_sp S_sp C₀_sp) N_sp K_sp ∈ theory D_mod pt)
    (hdeb_sp : le (placeDebit T_sp (signedSupport x_sp S_sp C₀_sp) D_sp) (E_sp * N_sp) ∈ theory D_mod pt)
    (hpri_sp : placePrior T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp N_sp K_sp E_sp v_sp
      (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ∈ theory D_mod pt)
    (hplaces_sp : signedBounds T_sp (signedSupport x_sp S_sp C₀_sp) x_sp S_sp m_sp ∈ theory D_mod pt)
    (hcap_sp : signedArchimedean x_sp S_sp
      (LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer.placeCeilingTop D_sp m_sp v_sp)
      (placeCeilingBottom D_sp m_sp v_sp) ∈ theory D_mod pt)
    (hrank_sp : le (rankFactor N_hb base_hb * v) ((rankFactor N_hb base_hb + one) * r) ∈ theory D_mod pt)
    (hlvl_sp : le ℓ_hb loss_hb ∈ theory D_mod pt)
    (hidx_sp : le idx_hb (num 3 * v * loss_hb) ∈ theory D_mod pt) :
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
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r v P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * v) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow v r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let h_b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_hk * (j_hk * j_hk)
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
        (top D_den (h_b.padded.arch u) * z.denominator k_col r) ⋏
      (h_b.fits ⋏ exactFeeAt D_den clearing F_L W_idx h_b.index ⋏
        exactFeeAt D_den clearing F_L W_gam h_b.gammaFinite ⋏
        exactFeeAt D_den clearing F_L W_vol h_b.volumeFinite) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp) ∈ theory D_mod pt :=
  OrderProgram.projected_hecke_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid
    hD_den rows_eq gap_eq keep_le reserve jet_fee round_fee loss_fee
    hc hF_lvl rows_diag tight_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hm_hk hr_hk hmsq_hk hb_hk hN_hk hcol_hk hz_hk hJ_hk hdig_hk hscale_hk hcost_hk hroom_hk
    hm_sp hS_sp hD_sp hN_sp he_sp hx_sp hsup_sp hdeb_sp hpri_sp hplaces_sp hcap_sp hrank_sp hlvl_sp hidx_sp

theorem TraceOrder.balanced_projected_hecke_voronoi_witness_package_model (c : PTm 1)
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
        theory D_mod pt)
    (hc : le one clearing ∈ theory D_mod pt)
    (hF_lvl : le one (fact L) ∈ theory D_mod pt)
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
    (tight_diag :
      let a_w := m * b_w
      let F_L := fact L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (D_den * f_cnt * a_w * pw A_log (num 3)) (two * ℓ_hb * (F_L * F_L * F_L)) ∈ theory D_mod pt)
    (paid_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      zle (ZT.ofNat (E_s * F_L) * a_arch.covolume)
        (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + E_s * (O_proj + F_L * X_proj)) - ZT.ofNat (E_s * a_w * c_cnt * l_pen))) ∈
        theory D_mod pt)
    (long_vol :
      let E_s := two * f_cnt
      let F_L := fact L
      let b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * r * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * r * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le k_col r ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let b := exactFeeBudget a_arch D_den clearing (fact L) W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) x_hk ∈ theory D_mod pt)
    (hm_hk : le m x_hk ∈ theory D_mod pt)
    (hr_hk : le (pw x_hk (num 5)) r ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * x_hk) ∈ theory D_mod pt)
    (hb_hk : le one b_hk ∈ theory D_mod pt)
    (hN_hk : le N_hb b_hk ∈ theory D_mod pt)
    (hcol_hk : le (D_den * (num 100 * f_cnt * (x_hk * b_hk))) ℓ_hb ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one m_sp ∈ theory D_mod pt)
    (hS_sp : le one S_sp ∈ theory D_mod pt)
    (hD_sp : le one D_sp ∈ theory D_mod pt)
    (hN_sp : le one N_sp ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hx_sp : nonzero x_sp ∈ theory D_mod pt)
    (hsup_sp : support T_sp (signedSupport x_sp S_sp C₀_sp) N_sp K_sp ∈ theory D_mod pt)
    (hdeb_sp : le (placeDebit T_sp (signedSupport x_sp S_sp C₀_sp) D_sp) (E_sp * N_sp) ∈ theory D_mod pt)
    (hpri_sp : placePrior T_sp (signedSupport x_sp S_sp C₀_sp) S_sp D_sp N_sp K_sp E_sp v_sp
      (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ∈ theory D_mod pt)
    (hplaces_sp : signedBounds T_sp (signedSupport x_sp S_sp C₀_sp) x_sp S_sp m_sp ∈ theory D_mod pt)
    (hcap_sp : signedArchimedean x_sp S_sp
      (LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer.placeCeilingTop D_sp m_sp v_sp)
      (placeCeilingBottom D_sp m_sp v_sp) ∈ theory D_mod pt)
    (hrank_sp : le (rankFactor N_hb base_hb * r) ((rankFactor N_hb base_hb + one) * r) ∈ theory D_mod pt)
    (hlvl_sp : le ℓ_hb loss_hb ∈ theory D_mod pt)
    (hidx_sp : le idx_hb (num 3 * r * loss_hb) ∈ theory D_mod pt) :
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
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def (traceToOrderProgram A c).enlarged.classNumber
      (NewtonUnitMatrix.charge N_vor t_hor) G_grp
    let f_ord := leastSampleOrders r r P_pow m P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody charge
    let y := sampledWitness U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let g := sampledQuotient f_ord M U_jet V_jet E_s S_wt G_s k (P_pow * m * r) Q_cost R_src c_center
    let fr := signedBlockPrice P_pow r r (E_s * F_L) Z_pad N_col β
    let u := monus k_col r
    let h_b := exactFeeBudget a_arch D_den clearing F_L W_idx W_gam W_vol
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_hk * (j_hk * j_hk)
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
        (top D_den (h_b.padded.arch u) * z.denominator k_col r) ⋏
      (h_b.fits ⋏ exactFeeAt D_den clearing F_L W_idx h_b.index ⋏
        exactFeeAt D_den clearing F_L W_gam h_b.gammaFinite ⋏
        exactFeeAt D_den clearing F_L W_vol h_b.volumeFinite) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp) ∈ theory D_mod pt :=
  OrderProgram.balanced_projected_hecke_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid
    hD_den rows_eq gap_eq keep_le reserve jet_fee round_fee loss_fee
    hc hF_lvl rows_diag tight_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hm_hk hr_hk hmsq_hk hb_hk hN_hk hcol_hk hz_hk hJ_hk hdig_hk hscale_hk hcost_hk hroom_hk
    hm_sp hS_sp hD_sp hN_sp he_sp hx_sp hsup_sp hdeb_sp hpri_sp hplaces_sp hcap_sp hrank_sp hlvl_sp hidx_sp

#print axioms settled_projected_hecke_geometry_of_arch_and_diagram
#print axioms OrderProgram.projected_hecke_voronoi_witness_package_model
#print axioms OrderProgram.balanced_projected_hecke_voronoi_witness_package_model
#print axioms TraceOrder.projected_hecke_voronoi_witness_package_model
#print axioms TraceOrder.balanced_projected_hecke_voronoi_witness_package_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
