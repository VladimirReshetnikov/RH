import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiLocalConjugationPackage
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PowerRootReductionAndLowerFloors
import IPRADerivations.Foundations.PowerRemainderAndFloorBudgets

/-! # General-rank `(r, v)` Voronoi witness packages with sample-floor nonvanishing

Unites `PowerRemainderAndFloorBudgets`, `PowerRootReductionAndLowerFloors`, and
`GeneralRankVoronoiLocalConjugationPackage` into zero-`GRH` end-to-end theorems
strictly outside `GRH/`:
1. `settled_floor_nonvanishing_cross_gram_package`: eliminates all three algebraic
   inverse witnesses (`U_inv`, `V_inv`, `W_inv`) AND abstract `hgram_norm`/`hG_unit`/
   `hZ_unit` from Wave 25, deriving `nonzero (f.q r)` from quantitative sample floors
   on `f.H r` (`f.q_nonzero_of_sample_floors`) and the three factor norms from paired
   cross-Gram side tests and unit gamma/volume exact-sample caps under `f.separable W_sep`.
2. `OrderProgram.floor_nonvanishing_cross_gram_voronoi_witness_package_model` and
   `OrderProgram.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model`.
3. `TraceOrder.floor_nonvanishing_cross_gram_voronoi_witness_package_model` and
   `TraceOrder.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness
  (sampledCost sampledLift sampledWitness scaledJet)
open LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (correctedFeeCost embeddingBlend embeddingLift gainCharge)
open LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds
  (directJetDenominator directJetNumerator sourceAllowance20)
open LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation (allowanceGeneral)
open LeanProofs.IPRA.Analysis.GeneralRankLeastSampleOrders
  (leastSampleOrders localSampleTest)
open LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison (gramCrossComparison)
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget (endpointsPaidGeneral)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open LeanProofs.IPRA.Analysis.LocalLatticeConjugationAndCells (localNewtonExtra)
open LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates toGramRates_positive)
open LeanProofs.IPRA.Analysis.PoweredPiBracketBounds
  (denominator numerator piDen piNum precision)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (bottom logBound top under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero prescribed)
open LeanProofs.IPRA.Analysis.RationalScalarRows (shaped)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins
  (archAllowance harmonicVolumeTest)
open LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison (sampledQuotient)
open LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (ArchRates exactFeeBudget placeBalance placeMesh signedSupport)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms
  (CorrectedGramData singleRank_checked singleRankTests)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget (sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold (weighted)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (completionHeightDifference directionCredit directionDivisor meshPriceCheck)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.ProjectionAllowanceAndGainSettlement (gainTarget)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets (lowerVolume rankFactor)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Sample-floor nonvanishing + cross-Gram settlement (zero unitTest)
-- ============================================================================

theorem settled_floor_nonvanishing_cross_gram_package
    {Δ : List (Fm PTm 1)}
    (a_arch : ArchRates 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (f : CorrectedGramData 1) (W_sep K_G K_Z U_nz V_nz B_nz K_nz : PTm 1)
    (r v N_far base ℓ loss idx D_den f_cnt L_sp S_far : PTm 1)
    (m_lift g_places k_rank c_cnt A_log P_log round_term : PTm 1)
    (Y_log W_mean R_diag O_branch q_tot u_fix X_log T_log H_jet J_rows U_col Δ_gap d_err e_sur h_keep : PTm 1)
    (C_com K_err O_proj S_allow X_proj : PTm 1)
    (x_hk b_hk j_hk Z_hk J_hk w_hk β_hk : PTm 1)
    (B_loc : PTm 2)
    (C₀_sp pwr_sp N_base M_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp : PTm 1)
    (hD : Δ ⊢[PRAAx] le one D_den)
    (hrv : Δ ⊢[PRAAx] le r v)
    (count_eq : Δ ⊢[PRAAx] f_cnt ≐ c_cnt * q_tot)
    (mean_eq : Δ ⊢[PRAAx] W_mean + u_fix * X_log + f_cnt * T_log + d_err ≐ f_cnt * Y_log + u_fix * T_log)
    (rows_eq : Δ ⊢[PRAAx] m_lift * (c_cnt * H_jet + k_rank * J_rows) +
      two * c_cnt * m_lift * (x_hk * b_hk) * d_err + e_sur ≐ R_diag + (two * f_cnt) * O_branch)
    (gap_eq : Δ ⊢[PRAAx] (two * f_cnt) * U_col + Δ_gap ≐ S_far * J_rows)
    (keep_le : Δ ⊢[PRAAx] le h_keep e_sur)
    (rows_diag :
      let F_lvl := fact L_sp
      Δ ⊢[PRAAx] le (F_lvl * F_lvl * (R_diag + (two * f_cnt) * (O_proj + S_allow + F_lvl * (X_proj + two))))
        (F_lvl * F_lvl * (m_lift * (c_cnt * H_jet + k_rank * J_rows)) +
          (two * f_cnt) * f_cnt * (x_hk * b_hk) * pw A_log (num 3)))
    (paid_diag :
      let F_lvl := fact L_sp
      Δ ⊢[PRAAx] zle (ZT.ofNat ((two * f_cnt) * F_lvl) * a_arch.covolume)
        (ZT.ofNat (D_den * r) * (ZT.ofNat (R_diag + (two * f_cnt) * (O_proj + F_lvl * X_proj)) -
          ZT.ofNat ((two * f_cnt) * (x_hk * b_hk) * c_cnt * P_log))))
    (long_vol :
      let F_lvl := fact L_sp
      let N_sp := N_base + localNewtonExtra (f.q r)
      let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f.degree * pwr_sp) F_lvl W_idx W_gam W_vol
      Δ ⊢[PRAAx] zle (ZT.ofNat (S_far * (two * f_cnt) * F_lvl) * b.volume +
          ZT.ofNat (D_den * v * m_lift * k_rank * Δ_gap))
        (ZT.ofNat (S_far * (two * f_cnt) * F_lvl * v * (ℓ + loss))))
    (idx_le :
      let F_lvl := fact L_sp
      let N_sp := N_base + localNewtonExtra (f.q r)
      let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f.degree * pwr_sp) F_lvl W_idx W_gam W_vol
      Δ ⊢[PRAAx] zle b.index (ZT.ofNat idx))
    (width_col : Δ ⊢[PRAAx] le f.columnCount v)
    (norm_short : Δ ⊢[PRAAx] zle a_arch.short (ZT.ofNat (rankFactor N_far base * ℓ)))
    (height_gam :
      let F_lvl := fact L_sp
      let N_sp := N_base + localNewtonExtra (f.q r)
      let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f.degree * pwr_sp) F_lvl W_idx W_gam W_vol
      Δ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ))
    (reserve : Δ ⊢[PRAAx] le (num 11 * r * ℓ + num 4) (r * (C_com * K_err)))
    -- Single cubic scale identity & Hecke denominator reserve inputs
    (hx_hk : Δ ⊢[PRAAx] le (num 4) x_hk)
    (hm_hk : Δ ⊢[PRAAx] le m_lift x_hk)
    (hr_hk : Δ ⊢[PRAAx] le (pw x_hk (num 5)) r)
    (hf_hk : Δ ⊢[PRAAx] le one f_cnt)
    (hcount_hk : Δ ⊢[PRAAx] g_places ≐ f_cnt)
    (hmsq_hk : Δ ⊢[PRAAx] le (m_lift * m_lift) (num 4 * x_hk))
    (hb_hk : Δ ⊢[PRAAx] le one b_hk)
    (hN_hk : Δ ⊢[PRAAx] le N_far b_hk)
    (hz_hk : Δ ⊢[PRAAx] le one Z_hk)
    (hJ_hk : Δ ⊢[PRAAx] le (num 100 * Z_hk) J_hk)
    (hdig_hk : Δ ⊢[PRAAx] le (j_hk * Z_hk) (num 3 * J_hk))
    (hscale_hk : Δ ⊢[PRAAx] D_den * f_cnt * (x_hk * b_hk) * (J_hk * J_hk * J_hk) ≐ ℓ * (Z_hk * Z_hk * Z_hk))
    (hmesh_hk : Δ ⊢[PRAAx] le (num 4 * Z_hk * A_log) (num 5 * fact L_sp * J_hk))
    (hround_hk : Δ ⊢[PRAAx] le round_term (b_hk * fact L_sp))
    (hcost_hk : Δ ⊢[PRAAx] le (D_den * m_lift * monus (succ r) m_lift * β_hk) (fact L_sp * ℓ))
    (hroom_hk : Δ ⊢[PRAAx] le (num 100 * ℓ) w_hk)
    -- Local conjugation & corrected prime-table inputs
    (hm_sp : Δ ⊢[PRAAx] le one f.degree)
    (hpwr_sp : Δ ⊢[PRAAx] le one pwr_sp)
    (hM_sp : Δ ⊢[PRAAx] le one M_sp)
    (hL_sp : Δ ⊢[PRAAx] le (M_sp * (N_base + localNewtonExtra (f.q r))) L_sp)
    (hN_le_C :
      let x_sp := f.q r
      let N_sp := N_base + localNewtonExtra x_sp
      Δ ⊢[PRAAx] le N_sp (signedSupport x_sp (f.degree * pwr_sp) C₀_sp))
    (hfunded_sp :
      let u := monus f.columnCount r
      let N_sp := N_base + localNewtonExtra (f.q r)
      let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f.degree
      Δ ⊢[PRAAx] le (gainCharge (net a_zb E_blend (f.degree * pwr_sp)) N_sp (var 0) D_den) M_sp)
    (harch_gain :
      let F_lvl := fact L_sp
      let u := monus f.columnCount r
      let N_sp := N_base + localNewtonExtra (f.q r)
      let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f.degree * pwr_sp) F_lvl W_idx W_gam W_vol
      Δ ⊢[PRAAx] zle (gainTarget one F_lvl one (b.padded.arch u + b.finite u)
        (completionHeightDifference N_far base ℓ r v H_sp loss vp_sp vm_sp gp_sp gm_sp idx))
        (ZT.ofNat D_den * (weighted a_zb (column M_sp L_sp)).sum N_sp (var 0)))
    (he_sp : Δ ⊢[PRAAx] le two err_sp)
    (hrow : Δ ⊢[PRAAx] le one f.rowCount)
    (hrcol : Δ ⊢[PRAAx] le r f.columnCount)
    (hsep : Δ ⊢[PRAAx] f.separable W_sep)
    (hV_nz : Δ ⊢[PRAAx] le one V_nz)
    (hB_nz : Δ ⊢[PRAAx] le one B_nz)
    (hg_nonneg : Δ ⊢[PRAAx] zle (ZT.ofNat zero) a_arch.gamma)
    (hv_nonneg : Δ ⊢[PRAAx] zle (ZT.ofNat zero) a_arch.volume)
    (hgram_tests :
      let F_lvl := fact L_sp
      let N_sp := N_base + localNewtonExtra (f.q r)
      let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f.degree * pwr_sp) F_lvl W_idx W_gam W_vol
      Δ ⊢[PRAAx] f.gramRateTests r W_sep (toGramRates b D_den (f.auxiliary r)))
    (hG_samples : Δ ⊢[PRAAx] f.samples f.G W_sep one one K_G)
    (hZ_samples : Δ ⊢[PRAAx] f.samples f.Z W_sep one one K_Z)
    (hcaps_nz : Δ ⊢[PRAAx] f.floorCaps (f.H r) W_sep U_nz V_nz B_nz K_nz)
    (hlow_nz : Δ ⊢[PRAAx] f.sampleFloors (f.H r) W_sep U_nz V_nz B_nz K_nz)
    (hsingle_sp :
      let u := f.auxiliary r
      let E_raw := embeddingBlend I_zb G_zb Z_zb (embeddingLift u)
      let N_sp := N_base + localNewtonExtra (f.q r)
      Δ ⊢[PRAAx] singleRankTests a_zb E_raw (f.A r) f.degree pwr_sp B_loc N_sp (var 0))
    (hrank_sp : Δ ⊢[PRAAx] le (rankFactor N_far base * v) ((rankFactor N_far base + one) * r))
    (hlvl_sp : Δ ⊢[PRAAx] le ℓ loss)
    (hidx_sp : Δ ⊢[PRAAx] le idx (num 3 * v * loss)) :
    let F_lvl := fact L_sp
    let S_sp := f.degree * pwr_sp
    let u := monus f.columnCount r
    let x_sp := f.q r
    let N_sp := N_base + localNewtonExtra x_sp
    let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den S_sp F_lvl W_idx W_gam W_vol
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f.degree
    let C_sp := signedSupport x_sp S_sp C₀_sp
    let T_tbl := table (net a_zb E_blend S_sp) N_sp C_sp (var 0)
    let R_msh := placeMesh T_tbl C_sp f.degree D_den
    let E := two * f_cnt
    let t := completionHeightDifference N_far base ℓ r v zero loss
      (two * (r * ℓ) + r * C_com * K_err) zero zero zero idx
    let z := toGramRates b D_den u
    let k_hk := monus (succ r) m_lift
    let A_hk := F_lvl * f_cnt * m_lift * b_hk * (j_hk * j_hk)
    Δ ⊢[PRAAx]
      meshPriceCheck r D_den one (directionDivisor F_lvl E m_lift q_tot) F_lvl
        Z_hk S_far m_lift g_places (x_hk * b_hk) J_hk round_term
        (b.padded.arch u + b.padded.finite u) t
        (directionCredit F_lvl f_cnt E m_lift (x_hk * b_hk) k_rank c_cnt A_log P_log Y_log W_mean
          R_diag O_branch q_tot u_fix X_log T_log S_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator f.columnCount r * bottom D_den (b.padded.arch u))
        (top D_den (b.padded.arch u) * z.denominator f.columnCount r) ⋏
      (b.fits ⋏ correctedFeeCost E_blend N_sp S_sp D_den M_sp L_sp (b.finite u)) ⋏
      placeBalance T_tbl C_sp S_sp D_den R_msh (R_msh * C_sp) (b.padded.arch u)
        (completionHeightDifference N_far base ℓ r v H_sp loss vp_sp vm_sp gp_sp gm_sp idx) ⋏
      le (D_den * m_lift * (num 3 * A_hk + r * β_hk + (num 10 * m_lift * N_far * F_lvl + k_hk * (num 6 * β_hk))))
        (F_lvl * w_hk) ⋏
      lowerVolume r v H_sp loss vp_sp vm_sp gp_sp gm_sp err_sp ⋏
      logBound (f.q r) S_sp D_den (ZT.ofNat (f.degree * S_sp) * b.padded.arch u) := by
  let F_lvl := fact L_sp
  let S_sp := f.degree * pwr_sp
  let u := f.auxiliary r
  let N_sp := N_base + localNewtonExtra (f.q r)
  let W_idx := (weighted (fees I_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
  let W_gam := (weighted (fees G_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
  let W_vol := (weighted (fees Z_zb one f.degree) (column M_sp L_sp)).sum N_sp (var 0)
  let b := exactFeeBudget a_arch D_den S_sp F_lvl W_idx W_gam W_vol
  let z := toGramRates b D_den u
  have hx_sp : Δ ⊢[PRAAx] nonzero (f.q r) :=
    f.q_nonzero_of_sample_floors r W_sep U_nz V_nz B_nz K_nz hm_sp hV_nz hB_nz hsep hcaps_nz hlow_nz
  have hconj_sp := singleRank_checked a_zb (embeddingBlend I_zb G_zb Z_zb (embeddingLift u))
    (f.A r) f.degree pwr_sp B_loc N_sp (var 0) hsingle_sp
  have hgram_norm : Δ ⊢[PRAAx] f.gramNormBound r z :=
    f.gramNormBound_of_tests r W_sep z hm_sp hrow hrcol
      (toGramRates_positive b D_den u hD) hsep hgram_tests
  have hG_unit : Δ ⊢[PRAAx] f.normBound f.G one one :=
    f.estimated f.G W_sep one one K_G hm_sp (shaped _ _) (le_refl one) hsep hG_samples
  have hZ_unit : Δ ⊢[PRAAx] f.normBound f.Z one one :=
    f.estimated f.Z W_sep one one K_Z hm_sp (shaped _ _) (le_refl one) hsep hZ_samples
  have hnorms :=
    f.norms_of_unit_bounds r D_den b hD hg_nonneg hv_nonneg hgram_norm hG_unit hZ_unit
  have hcap_sp := f.signedArchimedean_of_norms r S_sp D_den b hm_sp hD hnorms
  have hlog := f.log_of_norms r S_sp D_den b hm_sp hD hx_sp hnorms
  have hbase := settled_local_conjugation_and_cubic_scale_package
    a_arch a_zb I_zb G_zb Z_zb
    f.columnCount r v N_far base ℓ loss idx D_den f_cnt L_sp S_far
    m_lift g_places k_rank c_cnt A_log P_log round_term
    Y_log W_mean R_diag O_branch q_tot u_fix X_log T_log H_jet J_rows U_col Δ_gap d_err e_sur h_keep
    C_com K_err O_proj S_allow X_proj
    x_hk b_hk j_hk Z_hk J_hk w_hk β_hk
    (f.A r) B_loc C₀_sp f.degree pwr_sp N_base M_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp
    (b.padded.arch u)
    hD hrv count_eq mean_eq rows_eq gap_eq keep_le
    rows_diag paid_diag long_vol idx_le width_col norm_short height_gam reserve
    hx_hk hm_hk hr_hk hf_hk hcount_hk hmsq_hk hb_hk hN_hk hz_hk hJ_hk hdig_hk hscale_hk hmesh_hk hround_hk hcost_hk hroom_hk
    hm_sp hpwr_sp hM_sp hL_sp hN_le_C hfunded_sp harch_gain he_sp hx_sp hconj_sp hcap_sp hrank_sp hlvl_sp hidx_sp
  exact .andI hbase.andE₁ (.andI hbase.andE₂.andE₁ (.andI hbase.andE₂.andE₂.andE₁
    (.andI hbase.andE₂.andE₂.andE₂.andE₁ (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hlog))))))

-- Section 2: Combined `OrderProgram` and `TraceOrder` floor-nonvanishing cross-Gram packages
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
variable {a_arch : ArchRates 1} {a_zb I_zb G_zb Z_zb : ZB}
variable {O_proj S_allow X_proj x_hk b_hk j_hk Z_hk J_hk w_hk β_hk : PTm 1}
variable {B_loc : PTm 2}
variable {C₀_sp pwr_sp N_base M_sp H_sp vp_sp vm_sp gp_sp gm_sp err_sp : PTm 1}
variable {f_gram : CorrectedGramData 1} {W_sep K_G K_Z U_nz V_nz B_nz K_nz : PTm 1}

theorem OrderProgram.floor_nonvanishing_cross_gram_voronoi_witness_package_model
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
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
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
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * v * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * v * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le f_gram.columnCount v ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) m ∈ theory D_mod pt)
    (hr_hk : le (pw m (num 5)) r ∈ theory D_mod pt)
    (hcount_hk : (g_places ≐ f_cnt) ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * m) ∈ theory D_mod pt)
    (hN_hk : le N_hb b_w ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (m * b_w) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hmesh_hk : le (num 4 * Z_hk * harmonicLogNumerator M_jet b_w (fact L)) (num 5 * fact L * J_hk) ∈ theory D_mod pt)
    (hround_hk : le round_term (b_w * fact L) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one f_gram.degree ∈ theory D_mod pt)
    (hpwr_sp : le one pwr_sp ∈ theory D_mod pt)
    (hM_sp : le one M_sp ∈ theory D_mod pt)
    (hL_sp : le (M_sp * (N_base + localNewtonExtra (f_gram.q r))) L ∈ theory D_mod pt)
    (hN_le_C :
      let x_sp := f_gram.q r
      let N_sp := N_base + localNewtonExtra x_sp
      le N_sp (signedSupport x_sp (f_gram.degree * pwr_sp) C₀_sp) ∈ theory D_mod pt)
    (hfunded_sp :
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
      le (gainCharge (net a_zb E_blend (f_gram.degree * pwr_sp)) N_sp (var 0) D_den) M_sp ∈ theory D_mod pt)
    (harch_gain :
      let F_L := fact L
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (gainTarget one F_L one (b.padded.arch u + b.finite u)
        (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb))
        (ZT.ofNat D_den * (weighted a_zb (column M_sp L)).sum N_sp (var 0)) ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hrow : le one f_gram.rowCount ∈ theory D_mod pt)
    (hrcol : le r f_gram.columnCount ∈ theory D_mod pt)
    (hsep : f_gram.separable W_sep ∈ theory D_mod pt)
    (hV_nz : le one V_nz ∈ theory D_mod pt)
    (hB_nz : le one B_nz ∈ theory D_mod pt)
    (hg_nonneg : zle (ZT.ofNat zero) a_arch.gamma ∈ theory D_mod pt)
    (hv_nonneg : zle (ZT.ofNat zero) a_arch.volume ∈ theory D_mod pt)
    (hgram_tests :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramRateTests r W_sep (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt)
    (hG_samples : f_gram.samples f_gram.G W_sep one one K_G ∈ theory D_mod pt)
    (hZ_samples : f_gram.samples f_gram.Z W_sep one one K_Z ∈ theory D_mod pt)
    (hcaps_nz : f_gram.floorCaps (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hlow_nz : f_gram.sampleFloors (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hsingle_sp :
      let u := f_gram.auxiliary r
      let E_raw := embeddingBlend I_zb G_zb Z_zb (embeddingLift u)
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      singleRankTests a_zb E_raw (f_gram.A r) f_gram.degree pwr_sp B_loc N_sp (var 0) ∈ theory D_mod pt)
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
    let u := monus f_gram.columnCount r
    let S_sp := f_gram.degree * pwr_sp
    let x_sp := f_gram.q r
    let N_sp := N_base + localNewtonExtra x_sp
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let h_b := exactFeeBudget a_arch D_den S_sp F_L W_idx W_gam W_vol
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
    let C_sp := signedSupport x_sp S_sp C₀_sp
    let T_tbl := table (net a_zb E_blend S_sp) N_sp C_sp (var 0)
    let R_msh := placeMesh T_tbl C_sp f_gram.degree D_den
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_w * (j_hk * j_hk)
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
        Z_hk F_far m g_places a_w J_hk round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator f_gram.columnCount r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator f_gram.columnCount r) ⋏
      (h_b.fits ⋏ correctedFeeCost E_blend N_sp S_sp D_den M_sp L (h_b.finite u)) ⋏
      placeBalance T_tbl C_sp S_sp D_den R_msh (R_msh * C_sp) (h_b.padded.arch u)
        (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp ⋏
      logBound (f_gram.q r) S_sp D_den (ZT.ofNat (f_gram.degree * S_sp) * h_b.padded.arch u)) ∈ theory D_mod pt := by
  have hx_sp : nonzero (f_gram.q r) ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hV_nz, hB_nz, hsep, hcaps_nz, hlow_nz] =>
      f_gram.q_nonzero_of_sample_floors r W_sep U_nz V_nz B_nz K_nz hm_sp hV_nz hB_nz hsep hcaps_nz hlow_nz
  have hgram_norm :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramNormBound r (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hrow, hrcol, hD_den, hsep, hgram_tests] =>
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramNormBound_of_tests r W_sep (toGramRates b D_den (f_gram.auxiliary r))
        hm_sp hrow hrcol (toGramRates_positive b D_den (f_gram.auxiliary r) hD_den) hsep hgram_tests
  have hG_unit : f_gram.normBound f_gram.G one one ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hsep, hG_samples] =>
      f_gram.estimated f_gram.G W_sep one one K_G hm_sp (shaped _ _) (le_refl one) hsep hG_samples
  have hZ_unit : f_gram.normBound f_gram.Z one one ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hsep, hZ_samples] =>
      f_gram.estimated f_gram.Z W_sep one one K_Z hm_sp (shaped _ _) (le_refl one) hsep hZ_samples
  have hconj_sp := ipra_fact [hsingle_sp] =>
    singleRank_checked a_zb (embeddingBlend I_zb G_zb Z_zb (embeddingLift (f_gram.auxiliary r)))
      (f_gram.A r) f_gram.degree pwr_sp B_loc (N_base + localNewtonExtra (f_gram.q r)) (var 0) hsingle_sp
  have hnorms := ipra_fact [hD_den, hg_nonneg, hv_nonneg, hgram_norm, hG_unit, hZ_unit] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.norms_of_unit_bounds r D_den b hD_den hg_nonneg hv_nonneg hgram_norm hG_unit hZ_unit
  have hcap_sp := ipra_fact [hm_sp, hD_den, hnorms] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.signedArchimedean_of_norms r (f_gram.degree * pwr_sp) D_den b hm_sp hD_den hnorms
  have hlog := ipra_fact [hm_sp, hD_den, hx_sp, hnorms] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.log_of_norms r (f_gram.degree * pwr_sp) D_den b hm_sp hD_den hx_sp hnorms
  have hbase := OrderProgram.local_conjugation_voronoi_witness_package_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def) (P_deg := P_deg)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (k_col := f_gram.columnCount) (A_mat := f_gram.A r) (m_sp := f_gram.degree)
    (v_sp := (exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) (fact L)
      ((weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))
      ((weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))
      ((weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))).padded.arch (f_gram.auxiliary r))
    ord hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid
    hD_den rows_eq gap_eq keep_le reserve
    rows_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hr_hk hcount_hk hmsq_hk hN_hk hz_hk hJ_hk hdig_hk hscale_hk hmesh_hk hround_hk hcost_hk hroom_hk
    hm_sp hpwr_sp hM_sp hL_sp hN_le_C hfunded_sp harch_gain he_sp hx_sp hconj_sp hcap_sp hrank_sp hlvl_sp hidx_sp
  have hloc := hbase.2.2
  have hlast := ipra_fact [hloc, hlog] =>
    .andI hloc.andE₁ (.andI hloc.andE₂.andE₁ (.andI hloc.andE₂.andE₂.andE₁
      (.andI hloc.andE₂.andE₂.andE₂.andE₁ (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hlog))))))
  exact ⟨hbase.1, hbase.2.1, hlast⟩

theorem OrderProgram.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model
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
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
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
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * r * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * r * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le f_gram.columnCount r ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) m ∈ theory D_mod pt)
    (hr_hk : le (pw m (num 5)) r ∈ theory D_mod pt)
    (hcount_hk : (g_places ≐ f_cnt) ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * m) ∈ theory D_mod pt)
    (hN_hk : le N_hb b_w ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (m * b_w) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hmesh_hk : le (num 4 * Z_hk * harmonicLogNumerator M_jet b_w (fact L)) (num 5 * fact L * J_hk) ∈ theory D_mod pt)
    (hround_hk : le round_term (b_w * fact L) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one f_gram.degree ∈ theory D_mod pt)
    (hpwr_sp : le one pwr_sp ∈ theory D_mod pt)
    (hM_sp : le one M_sp ∈ theory D_mod pt)
    (hL_sp : le (M_sp * (N_base + localNewtonExtra (f_gram.q r))) L ∈ theory D_mod pt)
    (hN_le_C :
      let x_sp := f_gram.q r
      let N_sp := N_base + localNewtonExtra x_sp
      le N_sp (signedSupport x_sp (f_gram.degree * pwr_sp) C₀_sp) ∈ theory D_mod pt)
    (hfunded_sp :
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
      le (gainCharge (net a_zb E_blend (f_gram.degree * pwr_sp)) N_sp (var 0) D_den) M_sp ∈ theory D_mod pt)
    (harch_gain :
      let F_L := fact L
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (gainTarget one F_L one (b.padded.arch u + b.finite u)
        (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb))
        (ZT.ofNat D_den * (weighted a_zb (column M_sp L)).sum N_sp (var 0)) ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hrow : le one f_gram.rowCount ∈ theory D_mod pt)
    (hrcol : le r f_gram.columnCount ∈ theory D_mod pt)
    (hsep : f_gram.separable W_sep ∈ theory D_mod pt)
    (hV_nz : le one V_nz ∈ theory D_mod pt)
    (hB_nz : le one B_nz ∈ theory D_mod pt)
    (hg_nonneg : zle (ZT.ofNat zero) a_arch.gamma ∈ theory D_mod pt)
    (hv_nonneg : zle (ZT.ofNat zero) a_arch.volume ∈ theory D_mod pt)
    (hgram_tests :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramRateTests r W_sep (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt)
    (hG_samples : f_gram.samples f_gram.G W_sep one one K_G ∈ theory D_mod pt)
    (hZ_samples : f_gram.samples f_gram.Z W_sep one one K_Z ∈ theory D_mod pt)
    (hcaps_nz : f_gram.floorCaps (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hlow_nz : f_gram.sampleFloors (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hsingle_sp :
      let u := f_gram.auxiliary r
      let E_raw := embeddingBlend I_zb G_zb Z_zb (embeddingLift u)
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      singleRankTests a_zb E_raw (f_gram.A r) f_gram.degree pwr_sp B_loc N_sp (var 0) ∈ theory D_mod pt)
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
    let u := monus f_gram.columnCount r
    let S_sp := f_gram.degree * pwr_sp
    let x_sp := f_gram.q r
    let N_sp := N_base + localNewtonExtra x_sp
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let h_b := exactFeeBudget a_arch D_den S_sp F_L W_idx W_gam W_vol
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
    let C_sp := signedSupport x_sp S_sp C₀_sp
    let T_tbl := table (net a_zb E_blend S_sp) N_sp C_sp (var 0)
    let R_msh := placeMesh T_tbl C_sp f_gram.degree D_den
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_w * (j_hk * j_hk)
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
        Z_hk F_far m g_places a_w J_hk round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator f_gram.columnCount r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator f_gram.columnCount r) ⋏
      (h_b.fits ⋏ correctedFeeCost E_blend N_sp S_sp D_den M_sp L (h_b.finite u)) ⋏
      placeBalance T_tbl C_sp S_sp D_den R_msh (R_msh * C_sp) (h_b.padded.arch u)
        (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp ⋏
      logBound (f_gram.q r) S_sp D_den (ZT.ofNat (f_gram.degree * S_sp) * h_b.padded.arch u)) ∈ theory D_mod pt := by
  have hx_sp : nonzero (f_gram.q r) ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hV_nz, hB_nz, hsep, hcaps_nz, hlow_nz] =>
      f_gram.q_nonzero_of_sample_floors r W_sep U_nz V_nz B_nz K_nz hm_sp hV_nz hB_nz hsep hcaps_nz hlow_nz
  have hgram_norm :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramNormBound r (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hrow, hrcol, hD_den, hsep, hgram_tests] =>
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramNormBound_of_tests r W_sep (toGramRates b D_den (f_gram.auxiliary r))
        hm_sp hrow hrcol (toGramRates_positive b D_den (f_gram.auxiliary r) hD_den) hsep hgram_tests
  have hG_unit : f_gram.normBound f_gram.G one one ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hsep, hG_samples] =>
      f_gram.estimated f_gram.G W_sep one one K_G hm_sp (shaped _ _) (le_refl one) hsep hG_samples
  have hZ_unit : f_gram.normBound f_gram.Z one one ∈ theory D_mod pt :=
    ipra_fact [hm_sp, hsep, hZ_samples] =>
      f_gram.estimated f_gram.Z W_sep one one K_Z hm_sp (shaped _ _) (le_refl one) hsep hZ_samples
  have hconj_sp := ipra_fact [hsingle_sp] =>
    singleRank_checked a_zb (embeddingBlend I_zb G_zb Z_zb (embeddingLift (f_gram.auxiliary r)))
      (f_gram.A r) f_gram.degree pwr_sp B_loc (N_base + localNewtonExtra (f_gram.q r)) (var 0) hsingle_sp
  have hnorms := ipra_fact [hD_den, hg_nonneg, hv_nonneg, hgram_norm, hG_unit, hZ_unit] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.norms_of_unit_bounds r D_den b hD_den hg_nonneg hv_nonneg hgram_norm hG_unit hZ_unit
  have hcap_sp := ipra_fact [hm_sp, hD_den, hnorms] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.signedArchimedean_of_norms r (f_gram.degree * pwr_sp) D_den b hm_sp hD_den hnorms
  have hlog := ipra_fact [hm_sp, hD_den, hx_sp, hnorms] =>
    let F_L := fact L
    let N_sp := N_base + localNewtonExtra (f_gram.q r)
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
    f_gram.log_of_norms r (f_gram.degree * pwr_sp) D_den b hm_sp hD_den hx_sp hnorms
  have hbase := OrderProgram.balanced_local_conjugation_voronoi_witness_package_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def) (P_deg := P_deg)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (β := β) (k_col := f_gram.columnCount) (A_mat := f_gram.A r) (m_sp := f_gram.degree)
    (v_sp := (exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) (fact L)
      ((weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))
      ((weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))
      ((weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum (N_base + localNewtonExtra (f_gram.q r)) (var 0))).padded.arch (f_gram.auxiliary r))
    ord hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid
    hD_den rows_eq gap_eq keep_le reserve
    rows_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hr_hk hcount_hk hmsq_hk hN_hk hz_hk hJ_hk hdig_hk hscale_hk hmesh_hk hround_hk hcost_hk hroom_hk
    hm_sp hpwr_sp hM_sp hL_sp hN_le_C hfunded_sp harch_gain he_sp hx_sp hconj_sp hcap_sp hrank_sp hlvl_sp hidx_sp
  have hloc := hbase.2.2
  have hlast := ipra_fact [hloc, hlog] =>
    .andI hloc.andE₁ (.andI hloc.andE₂.andE₁ (.andI hloc.andE₂.andE₂.andE₁
      (.andI hloc.andE₂.andE₂.andE₂.andE₁ (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI hloc.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hlog))))))
  exact ⟨hbase.1, hbase.2.1, hlast⟩

theorem TraceOrder.floor_nonvanishing_cross_gram_voronoi_witness_package_model (c : PTm 1)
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
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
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
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * v * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * v * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le f_gram.columnCount v ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) m ∈ theory D_mod pt)
    (hr_hk : le (pw m (num 5)) r ∈ theory D_mod pt)
    (hcount_hk : (g_places ≐ f_cnt) ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * m) ∈ theory D_mod pt)
    (hN_hk : le N_hb b_w ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (m * b_w) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hmesh_hk : le (num 4 * Z_hk * harmonicLogNumerator M_jet b_w (fact L)) (num 5 * fact L * J_hk) ∈ theory D_mod pt)
    (hround_hk : le round_term (b_w * fact L) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one f_gram.degree ∈ theory D_mod pt)
    (hpwr_sp : le one pwr_sp ∈ theory D_mod pt)
    (hM_sp : le one M_sp ∈ theory D_mod pt)
    (hL_sp : le (M_sp * (N_base + localNewtonExtra (f_gram.q r))) L ∈ theory D_mod pt)
    (hN_le_C :
      let x_sp := f_gram.q r
      let N_sp := N_base + localNewtonExtra x_sp
      le N_sp (signedSupport x_sp (f_gram.degree * pwr_sp) C₀_sp) ∈ theory D_mod pt)
    (hfunded_sp :
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
      le (gainCharge (net a_zb E_blend (f_gram.degree * pwr_sp)) N_sp (var 0) D_den) M_sp ∈ theory D_mod pt)
    (harch_gain :
      let F_L := fact L
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (gainTarget one F_L one (b.padded.arch u + b.finite u)
        (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb))
        (ZT.ofNat D_den * (weighted a_zb (column M_sp L)).sum N_sp (var 0)) ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hrow : le one f_gram.rowCount ∈ theory D_mod pt)
    (hrcol : le r f_gram.columnCount ∈ theory D_mod pt)
    (hsep : f_gram.separable W_sep ∈ theory D_mod pt)
    (hV_nz : le one V_nz ∈ theory D_mod pt)
    (hB_nz : le one B_nz ∈ theory D_mod pt)
    (hg_nonneg : zle (ZT.ofNat zero) a_arch.gamma ∈ theory D_mod pt)
    (hv_nonneg : zle (ZT.ofNat zero) a_arch.volume ∈ theory D_mod pt)
    (hgram_tests :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramRateTests r W_sep (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt)
    (hG_samples : f_gram.samples f_gram.G W_sep one one K_G ∈ theory D_mod pt)
    (hZ_samples : f_gram.samples f_gram.Z W_sep one one K_Z ∈ theory D_mod pt)
    (hcaps_nz : f_gram.floorCaps (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hlow_nz : f_gram.sampleFloors (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hsingle_sp :
      let u := f_gram.auxiliary r
      let E_raw := embeddingBlend I_zb G_zb Z_zb (embeddingLift u)
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      singleRankTests a_zb E_raw (f_gram.A r) f_gram.degree pwr_sp B_loc N_sp (var 0) ∈ theory D_mod pt)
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
    let u := monus f_gram.columnCount r
    let S_sp := f_gram.degree * pwr_sp
    let x_sp := f_gram.q r
    let N_sp := N_base + localNewtonExtra x_sp
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let h_b := exactFeeBudget a_arch D_den S_sp F_L W_idx W_gam W_vol
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
    let C_sp := signedSupport x_sp S_sp C₀_sp
    let T_tbl := table (net a_zb E_blend S_sp) N_sp C_sp (var 0)
    let R_msh := placeMesh T_tbl C_sp f_gram.degree D_den
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r v zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_w * (j_hk * j_hk)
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
        Z_hk F_far m g_places a_w J_hk round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator f_gram.columnCount r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator f_gram.columnCount r) ⋏
      (h_b.fits ⋏ correctedFeeCost E_blend N_sp S_sp D_den M_sp L (h_b.finite u)) ⋏
      placeBalance T_tbl C_sp S_sp D_den R_msh (R_msh * C_sp) (h_b.padded.arch u)
        (completionHeightDifference N_hb base_hb ℓ_hb r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r v H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp ⋏
      logBound (f_gram.q r) S_sp D_den (ZT.ofNat (f_gram.degree * S_sp) * h_b.padded.arch u)) ∈ theory D_mod pt :=
  OrderProgram.floor_nonvanishing_cross_gram_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid
    hD_den rows_eq gap_eq keep_le reserve
    rows_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hr_hk hcount_hk hmsq_hk hN_hk hz_hk hJ_hk hdig_hk hscale_hk hmesh_hk hround_hk hcost_hk hroom_hk
    hm_sp hpwr_sp hM_sp hL_sp hN_le_C hfunded_sp harch_gain he_sp
    hrow hrcol hsep hV_nz hB_nz hg_nonneg hv_nonneg hgram_tests hG_samples hZ_samples hcaps_nz hlow_nz hsingle_sp
    hrank_sp hlvl_sp hidx_sp

theorem TraceOrder.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model (c : PTm 1)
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
    (rows_diag :
      let E_s := two * f_cnt
      let a_w := m * b_w
      let F_L := fact L
      let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
      let A_log := harmonicLogNumerator M_jet b_w F_L
      le (F_L * F_L * (R_diag + E_s * (O_proj + S_allow + F_L * (X_proj + two))))
        (F_L * F_L * (m * (c_cnt * (E_s * J_bal + a_w * V_per) + k * J_bal)) + E_s * f_cnt * a_w * pw A_log (num 3)) ∈
        theory D_mod pt)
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
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (ZT.ofNat (F_far * E_s * F_L) * b.volume + ZT.ofNat (D_den * r * m * k * Δ_gap))
        (ZT.ofNat (F_far * E_s * F_L * r * (ℓ_hb + loss_hb))) ∈ theory D_mod pt)
    (idx_le :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.index (ZT.ofNat idx_hb) ∈ theory D_mod pt)
    (width_col : le f_gram.columnCount r ∈ theory D_mod pt)
    (norm_short : zle a_arch.short (ZT.ofNat (rankFactor N_hb base_hb * ℓ_hb)) ∈ theory D_mod pt)
    (height_gam :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle b.gamma (ZT.ofNat ℓ_hb) ∈ theory D_mod pt)
    (hx_hk : le (num 4) m ∈ theory D_mod pt)
    (hr_hk : le (pw m (num 5)) r ∈ theory D_mod pt)
    (hcount_hk : (g_places ≐ f_cnt) ∈ theory D_mod pt)
    (hmsq_hk : le (m * m) (num 4 * m) ∈ theory D_mod pt)
    (hN_hk : le N_hb b_w ∈ theory D_mod pt)
    (hz_hk : le one Z_hk ∈ theory D_mod pt)
    (hJ_hk : le (num 100 * Z_hk) J_hk ∈ theory D_mod pt)
    (hdig_hk : le (j_hk * Z_hk) (num 3 * J_hk) ∈ theory D_mod pt)
    (hscale_hk : (D_den * f_cnt * (m * b_w) * (J_hk * J_hk * J_hk) ≐ ℓ_hb * (Z_hk * Z_hk * Z_hk)) ∈ theory D_mod pt)
    (hmesh_hk : le (num 4 * Z_hk * harmonicLogNumerator M_jet b_w (fact L)) (num 5 * fact L * J_hk) ∈ theory D_mod pt)
    (hround_hk : le round_term (b_w * fact L) ∈ theory D_mod pt)
    (hcost_hk : le (D_den * m * monus (succ r) m * β_hk) (fact L * ℓ_hb) ∈ theory D_mod pt)
    (hroom_hk : le (num 100 * ℓ_hb) w_hk ∈ theory D_mod pt)
    (hm_sp : le one f_gram.degree ∈ theory D_mod pt)
    (hpwr_sp : le one pwr_sp ∈ theory D_mod pt)
    (hM_sp : le one M_sp ∈ theory D_mod pt)
    (hL_sp : le (M_sp * (N_base + localNewtonExtra (f_gram.q r))) L ∈ theory D_mod pt)
    (hN_le_C :
      let x_sp := f_gram.q r
      let N_sp := N_base + localNewtonExtra x_sp
      le N_sp (signedSupport x_sp (f_gram.degree * pwr_sp) C₀_sp) ∈ theory D_mod pt)
    (hfunded_sp :
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
      le (gainCharge (net a_zb E_blend (f_gram.degree * pwr_sp)) N_sp (var 0) D_den) M_sp ∈ theory D_mod pt)
    (harch_gain :
      let F_L := fact L
      let u := monus f_gram.columnCount r
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      zle (gainTarget one F_L one (b.padded.arch u + b.finite u)
        (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb))
        (ZT.ofNat D_den * (weighted a_zb (column M_sp L)).sum N_sp (var 0)) ∈ theory D_mod pt)
    (he_sp : le two err_sp ∈ theory D_mod pt)
    (hrow : le one f_gram.rowCount ∈ theory D_mod pt)
    (hrcol : le r f_gram.columnCount ∈ theory D_mod pt)
    (hsep : f_gram.separable W_sep ∈ theory D_mod pt)
    (hV_nz : le one V_nz ∈ theory D_mod pt)
    (hB_nz : le one B_nz ∈ theory D_mod pt)
    (hg_nonneg : zle (ZT.ofNat zero) a_arch.gamma ∈ theory D_mod pt)
    (hv_nonneg : zle (ZT.ofNat zero) a_arch.volume ∈ theory D_mod pt)
    (hgram_tests :
      let F_L := fact L
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
      let b := exactFeeBudget a_arch D_den (f_gram.degree * pwr_sp) F_L W_idx W_gam W_vol
      f_gram.gramRateTests r W_sep (toGramRates b D_den (f_gram.auxiliary r)) ∈ theory D_mod pt)
    (hG_samples : f_gram.samples f_gram.G W_sep one one K_G ∈ theory D_mod pt)
    (hZ_samples : f_gram.samples f_gram.Z W_sep one one K_Z ∈ theory D_mod pt)
    (hcaps_nz : f_gram.floorCaps (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hlow_nz : f_gram.sampleFloors (f_gram.H r) W_sep U_nz V_nz B_nz K_nz ∈ theory D_mod pt)
    (hsingle_sp :
      let u := f_gram.auxiliary r
      let E_raw := embeddingBlend I_zb G_zb Z_zb (embeddingLift u)
      let N_sp := N_base + localNewtonExtra (f_gram.q r)
      singleRankTests a_zb E_raw (f_gram.A r) f_gram.degree pwr_sp B_loc N_sp (var 0) ∈ theory D_mod pt)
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
    let u := monus f_gram.columnCount r
    let S_sp := f_gram.degree * pwr_sp
    let x_sp := f_gram.q r
    let N_sp := N_base + localNewtonExtra x_sp
    let W_idx := (weighted (fees I_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_gam := (weighted (fees G_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let W_vol := (weighted (fees Z_zb one f_gram.degree) (column M_sp L)).sum N_sp (var 0)
    let h_b := exactFeeBudget a_arch D_den S_sp F_L W_idx W_gam W_vol
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u)) one f_gram.degree
    let C_sp := signedSupport x_sp S_sp C₀_sp
    let T_tbl := table (net a_zb E_blend S_sp) N_sp C_sp (var 0)
    let R_msh := placeMesh T_tbl C_sp f_gram.degree D_den
    let t_hb := completionHeightDifference N_hb base_hb ℓ_hb r r zero loss_hb
      (two * (r * ℓ_hb) + r * C_com * K_err) zero zero zero idx_hb
    let z := toGramRates h_b D_den u
    let k_hk := monus (succ r) m
    let A_hk := F_L * f_cnt * m * b_w * (j_hk * j_hk)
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
        Z_hk F_far m g_places a_w J_hk round_term
        (h_b.padded.arch u + h_b.padded.finite u) t_hb
        (directionCredit F_L f_cnt E_s m a_w k c_cnt A_log l_pen Y_log W_mean
          R_diag O_branch_hb q_m u_fix y_log t_log F_far Δ_gap) ⋏
      z.positive ⋏
      le (z.numerator f_gram.columnCount r * bottom D_den (h_b.padded.arch u))
        (top D_den (h_b.padded.arch u) * z.denominator f_gram.columnCount r) ⋏
      (h_b.fits ⋏ correctedFeeCost E_blend N_sp S_sp D_den M_sp L (h_b.finite u)) ⋏
      placeBalance T_tbl C_sp S_sp D_den R_msh (R_msh * C_sp) (h_b.padded.arch u)
        (completionHeightDifference N_hb base_hb ℓ_hb r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp idx_hb) ⋏
      le (D_den * m * (num 3 * A_hk + r * β_hk + (num 10 * m * N_hb * F_L + k_hk * (num 6 * β_hk))))
        (F_L * w_hk) ⋏
      lowerVolume r r H_sp loss_hb vp_sp vm_sp gp_sp gm_sp err_sp ⋏
      logBound (f_gram.q r) S_sp D_den (ZT.ofNat (f_gram.degree * S_sp) * h_b.padded.arch u)) ∈ theory D_mod pt :=
  OrderProgram.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model
    (LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid
    hD_den rows_eq gap_eq keep_le reserve
    rows_diag paid_diag long_vol idx_le width_col norm_short height_gam
    hx_hk hr_hk hcount_hk hmsq_hk hN_hk hz_hk hJ_hk hdig_hk hscale_hk hmesh_hk hround_hk hcost_hk hroom_hk
    hm_sp hpwr_sp hM_sp hL_sp hN_le_C hfunded_sp harch_gain he_sp
    hrow hrcol hsep hV_nz hB_nz hg_nonneg hv_nonneg hgram_tests hG_samples hZ_samples hcaps_nz hlow_nz hsingle_sp
    hrank_sp hlvl_sp hidx_sp

#print axioms settled_floor_nonvanishing_cross_gram_package
#print axioms OrderProgram.floor_nonvanishing_cross_gram_voronoi_witness_package_model
#print axioms OrderProgram.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model
#print axioms TraceOrder.floor_nonvanishing_cross_gram_voronoi_witness_package_model
#print axioms TraceOrder.balanced_floor_nonvanishing_cross_gram_voronoi_witness_package_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
