import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.WeightedLevelTargetAndClassBalance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GeneralRankVoronoiCompleteWitnessPackage
import IPRADerivations.Foundations.SignedVolumeAndCompletionBudgets

/-! # Windowed general-rank `(r, v)` Voronoi witness packages

Combines `IntegralTail`, `WeightedLevelTargetAndClassBalance`,
`SignedVolumeAndCompletionBudgets`, and `GeneralRankVoronoiCompleteWitnessPackage`
into zero-`GRH` modules outside `GRH/`:
1. `samplePrimeLimit` and `samplePrimeSupport` restricting all-prime local tests
   to primes below `succ (N_far + denominatorOf g + denominatorOf y)` that are
   either active or divide a factor denominator.
2. `localSampleTest_of_nonpositive_threshold`, `localSampleTest_of_inactive_integral`,
   and `localSampleTest_until_limit_and_support_model`.
3. `OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model` and
   `OrderProgram.balanced_windowed_voronoi_witness_package_of_scalar_near_model`,
   automatically discharging `h56` (via `rank_fraction_32_33`), `balance` and `room`
   (via `class_balance_and_slack_room`), and `jet` (via `HarmonicLogFactorial.lower`).
4. `TraceOrder.windowed_voronoi_witness_package_of_scalar_near_model` and
   `TraceOrder.balanced_windowed_voronoi_witness_package_of_scalar_near_model`. -/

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
open LeanProofs.IPRA.Analysis.PoweredPiBracketBounds
  (denominator numerator piDen piNum precision)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.RationalNormalForm (denominator_positive)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed value value_nonnegative_of_integral)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins
  (archAllowance harmonicVolumeTest)
open LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison (sampledQuotient)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget (sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedLevelTargetAndClassBalance
  (class_balance_and_slack_room levelSlackTerm meanDefect)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff mem_or_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
  (rankFactor rank_fraction_32_33)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Prime support and finite-window reduction for `localSampleTest`
-- ============================================================================

/-- Finite upper bound covering `N_far` and every prime dividing `denominatorOf g`
or `denominatorOf y`. -/
def samplePrimeLimit (N_far g y : PTm 1) : PTm 1 :=
  succ (N_far + denominatorOf g + denominatorOf y)

/-- Support predicate: either the prime is active (`activeBit ≐ one`) or it divides
one of the two factor denominators. -/
def samplePrimeSupport (activeBit g y p : PTm 1) : Fm PTm 1 :=
  (activeBit ≐ one) ⋎ dvd p (denominatorOf g) ⋎ dvd p (denominatorOf y)

/-- Whenever `threshold ≤ 0`, `unit ≥ 0`, and both factors have nonnegative valuation
at `p`, `localSampleTest` holds automatically. -/
theorem localSampleTest_of_nonpositive_threshold
    {Γ : List (Fm PTm 1)}
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem g y p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (ht : Γ ⊢[PRAAx] zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero))
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (unitBody.subst ![p, var 0]))
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p g))
    (hy : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p y)) :
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow g y p := by
  unfold localSampleTest
  ipra_zle
    𝔞 (pw two p * (two * (e * L_lifts * P_pow * r))) * zsl ht +
    𝔞 (pw two p * (L_lifts * P_pow)) * (zsl hg + zsl hy) +
    𝔞 (pw two p * (L_lifts * (v * k * (e * L_lifts * k)))) * zsl hU +
    𝔞 (pw two p * (two * (e * L_lifts * inst2 indexBody p (var 0)) +
      L_lifts * (v * R_rank * val p (pw p (e * inst2 chargeRow p (var 0)))) +
      e * L_lifts * P_pow * errCopies * errExp * val p errOrder)) +
    𝔞 (e * L_lifts * P_pow * errRem)

/-- Specialization of `localSampleTest_of_nonpositive_threshold` to factors that are
`p`-integral. -/
theorem localSampleTest_of_inactive_integral
    {Γ : List (Fm PTm 1)}
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem g y p : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero))
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (unitBody.subst ![p, var 0]))
    (hg : Γ ⊢[PRAAx] integral p g)
    (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
      thresholdBody unitBody indexBody chargeRow g y p :=
  localSampleTest_of_nonpositive_threshold r v e L_lifts P_pow k R_rank
    errCopies errExp errOrder errRem g y p thresholdBody unitBody indexBody chargeRow
    ht hU (value_nonnegative_of_integral hp hg) (value_nonnegative_of_integral hp hy)

private theorem not_dvd_of_lt {Γ : List (Fm PTm 1)} {p d : PTm 1}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hlt : Γ ⊢[PRAAx] lt d p) :
    Γ ⊢[PRAAx] neg (dvd p d) :=
  .impI (lt_irrefl _ _ (le_trans hlt.wk
    (dvd_le' (Common.pos_of_two_le hp.wk.andE₁) Prf.hyp0 (Common.pos_of_one_le hd.wk))))

private theorem split_samplePrimeLimit {Γ : List (Fm PTm 1)} {N_far g y p : PTm 1}
    (h : Γ ⊢[PRAAx] le (samplePrimeLimit N_far g y) p) :
    Γ ⊢[PRAAx] le N_far p ⋏ lt (denominatorOf g) p ⋏ lt (denominatorOf y) p := by
  dsimp only [samplePrimeLimit] at h
  exact .andI
    (by ipra_le sl h + 1 + 𝔞 (denominatorOf g) + 𝔞 (denominatorOf y))
    (.andI
      (by ipra_le sl h + 𝔞 N_far + 𝔞 (denominatorOf y))
      (by ipra_le sl h + 𝔞 N_far + 𝔞 (denominatorOf g)))

/-- In a generated model `theory D_mod pt`, reduces the all-prime `localSampleTest`
obligation to primes `p < samplePrimeLimit N_far g y` satisfying `samplePrimeSupport`. -/
theorem localSampleTest_until_limit_and_support_model
    {D_mod : PRAModel} {pt : D_mod.V}
    (r v e L_lifts P_pow k R_rank : PTm 1)
    (errCopies errExp errOrder errRem N_far g y : PTm 1)
    (thresholdBody unitBody : ZT 2) (indexBody chargeRow : PTm 2) (activeBody : PTm 2)
    (hU_all : ∀ p : PTm 1,
      (prime p ⟶ zle (ZT.ofNat zero) (unitBody.subst ![p, var 0])) ∈ theory D_mod pt)
    (hbit : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (inst2 activeBody p (var 0) ≐ zero ⋎ inst2 activeBody p (var 0) ≐ one) ∈ theory D_mod pt)
    (hoff_T : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (inst2 activeBody p (var 0) ≐ zero ⟶
        zle (thresholdBody.subst ![p, var 0]) (ZT.ofNat zero)) ∈ theory D_mod pt)
    (hoff_far : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      (le N_far p ⟶ inst2 activeBody p (var 0) ≐ zero) ∈ theory D_mod pt)
    (htest : ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      lt p (samplePrimeLimit N_far g y) ∈ theory D_mod pt →
      samplePrimeSupport (inst2 activeBody p (var 0)) g y p ∈ theory D_mod pt →
      localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody chargeRow g y p ∈ theory D_mod pt) :
    ∀ p : PTm 1, prime p ∈ theory D_mod pt →
      localSampleTest r v e L_lifts P_pow k R_rank errCopies errExp errOrder errRem
        thresholdBody unitBody indexBody chargeRow g y p ∈ theory D_mod pt := by
  intro p hp
  have hUp := hU_all p
  have hU : zle (ZT.ofNat zero) (unitBody.subst ![p, var 0]) ∈ theory D_mod pt := by
    ipra_derive [hUp, hp]
    exact hUp.impE hp
  have hcmp := of_derivation (M := D_mod) (x := pt) .nil (lt_or_le p (samplePrimeLimit N_far g y))
  have hoffTp := hoff_T p hp
  rcases mem_or_iff.mp hcmp with hlt | hge
  · rcases mem_or_iff.mp (hbit p hp) with hzero | hone
    · by_cases hg_dvd : dvd p (denominatorOf g) ∈ theory D_mod pt
      · exact htest p hp hlt (mem_or_iff.mpr (Or.inr (mem_or_iff.mpr (Or.inl hg_dvd))))
      by_cases hy_dvd : dvd p (denominatorOf y) ∈ theory D_mod pt
      · exact htest p hp hlt (mem_or_iff.mpr (Or.inr (mem_or_iff.mpr (Or.inr hy_dvd))))
      ipra_derive [hp, hU, hoffTp, hzero, hg_neg := mem_neg_iff.mpr hg_dvd, hy_neg := mem_neg_iff.mpr hy_dvd]
      exact localSampleTest_of_inactive_integral r v e L_lifts P_pow k R_rank
        errCopies errExp errOrder errRem g y p thresholdBody unitBody indexBody chargeRow
        hp (hoffTp.impE hzero) hU hg_neg hy_neg
    · exact htest p hp hlt (mem_or_iff.mpr (Or.inl hone))
  · have hoffFarp := hoff_far p hp
    ipra_derive [hp, hU, hoffTp, hoffFarp, hge]
    have hlim := split_samplePrimeLimit hge
    have ht := hoffTp.impE (hoffFarp.impE hlim.andE₁)
    have hg_int := not_dvd_of_lt hp (denominator_positive g) hlim.andE₂.andE₁
    have hy_int := not_dvd_of_lt hp (denominator_positive y) hlim.andE₂.andE₂
    exact localSampleTest_of_inactive_integral r v e L_lifts P_pow k R_rank
      errCopies errExp errOrder errRem g y p thresholdBody unitBody indexBody chargeRow
      hp ht hU hg_int hy_int

-- ============================================================================
-- Section 2: Windowed `OrderProgram.enlarged.classNumber` + Voronoi packages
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

/-- End-to-end general-rank `(r, v)` Voronoi witness package automatically discharging
`h56` (via `rank_fraction_32_33`), `balance` and `room` (via `class_balance_and_slack_room`),
and `jet` (via `HarmonicLogFactorial.lower`). -/
theorem OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model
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
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt) :
    let E_s := two * f_cnt
    let _a_w := m * b_w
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
  intro E_s a_w
  let F_L := fact L
  let Y_log := harmonicLogNumerator M_jet a_w F_L
  let A_log := harmonicLogNumerator M_jet b_w F_L
  let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
  let H_jet := E_s * J_bal + a_w * V_per
  let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
  let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
      harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
    harmonicLogNumerator M_jet D_disc F_L
  let d_err := meanDefect f_cnt u_fix W_mean y_log t_log Y_log
  let R_slack := levelSlackTerm f_cnt m a_w E_s Y_log W_mean cp cn A_log l_pen H_jet
  let X := ap2 (sumF (principalBody * column B L)) M (var 0)
  have hE : le one E_s ∈ theory D_mod pt :=
    ipra_fact [hf1] => Common.one_le_mul _ _ Common.one_le_two hf1
  have hwidth : le (m * b_w) a_w ∈ theory D_mod pt :=
    of_derivation .nil (le_refl _)
  have h56 : le (num 5 * v) (num 6 * r) ∈ theory D_mod pt :=
    ipra_fact [hN7, hb1, hrv, hrank_frac] =>
      (rank_fraction_32_33 N_vor b_w r v hN7 hb1 hrv hrank_frac).andE₂
  have hjet : le (a_w * Y_log) (J_bal + a_w * F_L) ∈ theory D_mod pt :=
    ipra_fact [hm1, hb1, hr_prec, hmesh_jet, hfact_a] =>
      LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial.lower a_w M_jet L
        (Common.one_le_mul _ _ hm1 hb1) (le_trans hr_prec hmesh_jet) hfact_a
  have hbal_room := ipra_fact [hf1, count_eq, mean_lo, paid_harm, level, hjet, placement, gain] =>
    class_balance_and_slack_room q_m c_cnt f_cnt m b_w N_bal B_bal F_far m l_pen A_log u_fix X
      Y_log W_mean cp cn y_log t_log V_per C_per G_per J_bal gp gn F_L
      hf1 count_eq mean_lo paid_harm level hjet placement gain
  exact OrderProgram.complete_voronoi_witness_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (E_s := E_s) (a_w := a_w) (Z_m := N_bal * B_bal)
    (H_jet := H_jet) (R_slack := R_slack) (d_err := d_err) (A_log := A_log)
    ord hB hBM hE hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hrv h56 hEF pad pos unit_pos_prod power count hwidth hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq
    (ipra_fact [hbal_room] => hbal_room.andE₁)
    (ipra_fact [hbal_room] => hbal_room.andE₂)
    scalar_lo lower_diag logs_base col_paid aux_paid

/-- Balanced (`v = r`) specialization of
`OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model`, requiring neither
`hrank_frac` nor `aux_paid`. -/
theorem OrderProgram.balanced_windowed_voronoi_witness_package_of_scalar_near_model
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
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let E_s := two * f_cnt
    let _a_w := m * b_w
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
  intro E_s a_w
  let F_L := fact L
  let Y_log := harmonicLogNumerator M_jet a_w F_L
  let A_log := harmonicLogNumerator M_jet b_w F_L
  let J_bal := harmonicLogNumerator M_jet (fact a_w) F_L
  let H_jet := E_s * J_bal + a_w * V_per
  let G_per := E_s * harmonicLogNumerator M_jet (numerator (precision p_exp)) F_L
  let C_per := E_s * (harmonicLogNumerator M_jet I_prin F_L +
      harmonicLogNumerator M_jet (denominator (precision p_exp)) F_L) +
    harmonicLogNumerator M_jet D_disc F_L
  let d_err := meanDefect f_cnt u_fix W_mean y_log t_log Y_log
  let R_slack := levelSlackTerm f_cnt m a_w E_s Y_log W_mean cp cn A_log l_pen H_jet
  let X := ap2 (sumF (principalBody * column B L)) M (var 0)
  have hE : le one E_s ∈ theory D_mod pt :=
    ipra_fact [hf1] => Common.one_le_mul _ _ Common.one_le_two hf1
  have hwidth : le (m * b_w) a_w ∈ theory D_mod pt :=
    of_derivation .nil (le_refl _)
  have hjet : le (a_w * Y_log) (J_bal + a_w * F_L) ∈ theory D_mod pt :=
    ipra_fact [hm1, hb1, hr_prec, hmesh_jet, hfact_a] =>
      LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial.lower a_w M_jet L
        (Common.one_le_mul _ _ hm1 hb1) (le_trans hr_prec hmesh_jet) hfact_a
  have hbal_room := ipra_fact [hf1, count_eq, mean_lo, paid_harm, level, hjet, placement, gain] =>
    class_balance_and_slack_room q_m c_cnt f_cnt m b_w N_bal B_bal F_far m l_pen A_log u_fix X
      Y_log W_mean cp cn y_log t_log V_per C_per G_per J_bal gp gn F_L
      hf1 count_eq mean_lo paid_harm level hjet placement gain
  exact OrderProgram.balanced_complete_voronoi_witness_package_of_scalar_near_model
    (c₀ := c₀) (c₃ := c₃) (D_def := D_def)
    (errCopies := errCopies) (errExp := errExp) (errOrder := errOrder) (errRem := errRem)
    (E_s := E_s) (a_w := a_w) (Z_m := N_bal * B_bal)
    (H_jet := H_jet) (R_slack := R_slack) (d_err := d_err) (A_log := A_log) (β := β)
    ord hB hBM hE hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hwidth hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq
    (ipra_fact [hbal_room] => hbal_room.andE₁)
    (ipra_fact [hbal_room] => hbal_room.andE₂)
    scalar_lo lower_diag logs_base col_paid

-- ============================================================================
-- Section 3: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.windowed_voronoi_witness_package_of_scalar_near_model (c : PTm 1)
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
      zle (ZT.ofNat (K_s * m * k * J_jet)) (ZT.ofNat (E_s * fact L) * β) ∈ theory D_mod pt) :
    let E_s := two * f_cnt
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
  OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN hN7 he_v het hG1 hr1 hrv hrank_frac hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid aux_paid

theorem TraceOrder.balanced_windowed_voronoi_witness_package_of_scalar_near_model (c : PTm 1)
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
        ZT.ofNat (E_s * a_w * c_cnt * l_pen))) N_col ∈ theory D_mod pt) :
    let E_s := two * f_cnt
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
  OrderProgram.balanced_windowed_voronoi_witness_package_of_scalar_near_model
    (traceToOrderProgram_mem_orderData hidx)
    hB hBM hG hK hb1 hH_sq hF_far hP_pow hm1 hk1 hf1 hX_far hD_vol hI hD_disc hp_lvl
    huf hwb hN he_v het hG1 hr1 hEF pad pos unit_pos_prod power count hell
    hr_prec hkr hp_ge hmesh_jet h384 hlen12 hj_pi fb hfact_a fi fd fp fP fQ paid_harm center_lo center_hi
    high_src mesh_vol later_vol hx_sq paid_end hU_all hoff_above hrows_spec hpt_H hpt_U
    pos_qZ scale ht hw hloss mesh_rev paid_err count_eq mean_lo level placement gain scalar_lo
    lower_diag logs_base col_paid

#print axioms localSampleTest_of_nonpositive_threshold
#print axioms localSampleTest_of_inactive_integral
#print axioms localSampleTest_until_limit_and_support_model
#print axioms OrderProgram.windowed_voronoi_witness_package_of_scalar_near_model
#print axioms OrderProgram.balanced_windowed_voronoi_witness_package_of_scalar_near_model
#print axioms TraceOrder.windowed_voronoi_witness_package_of_scalar_near_model
#print axioms TraceOrder.balanced_windowed_voronoi_witness_package_of_scalar_near_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
