import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CompensatedLiftAndSampledWitness
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankPrescribedQuotientComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.CubicLogarithmMeshes

/-! # Harmonic jet row growth, cubic-mesh sampled witnesses, and quotient comparisons

Connects `CompensatedLiftAndSampledWitness`, `CubicLogarithmMeshes`, and
`GeneralRankPrescribedQuotientComparison` outside `GRH/` with zero `GRH/` imports:
1. `jetRow`, `jet_row_above`, `jet_row_above_at_weight`, and `scaledJet_row_above`
   (generalizing `TerminalGainArchJetRows` and `TerminalGainArchScaledJet.row` to
   arbitrary arity `n`).
2. `sampledQuotient`, `sampledWitness_eq_ceilingLift`, and
   `sampledQuotient_eq_prescribedQuotient`.
3. `sampledWitness_sampled_of_cubic_mesh` (extracting the pure cubic-mesh core of
   `OrdinaryQuerySourceVolume.sampled_of_source` and `OrdinaryQuerySourceLift.sourceLift_test`).
4. `sampledLiftOrder_gram_upper` discharging the `upper` hypothesis of
   `GeneralRankGramPriceCancellation.compare_general`.
5. End-to-end `PRAModel` theorems `sampledQuotient_split_cost_and_gramCross_of_centered`
   and `sampledQuotient_split_cost_and_gramCross_of_scalar_near`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialThree (fact_le_falling)
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
  (paid_on_mesh sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic
  (harmonicLogNumerator harmonic_log_numerator_mono harmonic_log_numerator_mul_bounds
   harmonic_log_numerator_pow_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open LeanProofs.IPRA.IntOrder (zabs)
open CompensatedLiftAndSampledWitness
  (diagramPrice sampleCharge sampledCost sampledLift sampledLiftOrder sampledLiftOrder_upper
   sampledWitness sampled_of_cost sampled_witness_bounds scaledJet)
open GammaEulerMesh (factorial_positive)
open GeneralRankGramPriceCancellation (allowanceGeneral)
open GeneralRankPrescribedQuotientComparison
  (ceilingLift gramCrossComparison gramCross_prescribedQuotient_of_centered_general
   gramCross_prescribedQuotient_of_scalar_near_general prescribedQuotient
   prescribedQuotient_nonzero_and_split)
open GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral retainedDiscountGeneral)
open Products (fact)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCofactorMinorBounds (factorial_mono)
open RationalDivision (divide)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonzero prescribed)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Harmonic jet factorial row growth (arbitrary arity `n`)
-- ============================================================================

/-- Unscaled harmonic jet row `logNum M (fact L) (fact j) + j * period`. -/
def jetRow (M L period j : PTm n) : PTm n :=
  harmonicLogNumerator M (fact j) (fact L) + j * period

theorem jet_row_above (l r_len e B M L period : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r_len + e))
    (box : Γ ⊢[PRAAx] le (r_len + e) B)
    (paid : Γ ⊢[PRAAx] le (M * (fact r_len * pw B e)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (jetRow M L period l)
      (jetRow M L period r_len + e * (harmonicLogNumerator M B F + period + two * quo F M)) := by
  intro F
  let R := fact r_len
  let H := pw B e
  have hR : Γ ⊢[PRAAx] le one R := OrderTactics.factF_one_le _ _
  have hH := pw_one_le hB e
  have hup := le_trans (factorial_mono l (r_len + e) len)
    (le_trans (fact_le_falling r_len e) (mul_le_mul_left R (pw_le_pw e box)))
  have Hpaid : Γ ⊢[PRAAx] le (M * H) L :=
    le_trans (mul_le_mul_left M (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hR))) paid
  have hlog : Γ ⊢[PRAAx] le (harmonicLogNumerator M (fact l) F)
      (harmonicLogNumerator M (R * H) F) := harmonic_log_numerator_mono hup
  have hsplit := (harmonic_log_numerator_mul_bounds hM hR hH paid).andE₂
  have hpow := (harmonic_log_numerator_pow_bounds hM hB Hpaid).andE₂
  have hrem := mul_le_mul_right (quo F M) he
  have hper := mul_le_mul_right period len
  ipra_le [jetRow, F, R, H, two] sl hlog + sl hsplit + sl hpow + sl hrem + sl hper

theorem jet_row_above_at_weight (l r_len e b M L period : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r_len + e))
    (box : Γ ⊢[PRAAx] le (r_len + e) (pw b two))
    (paid : Γ ⊢[PRAAx] le (M * (fact r_len * pw (pw b two) e)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (jetRow M L period l)
      (jetRow M L period r_len + e * (two * harmonicLogNumerator M b F + period + num 4 * quo F M)) := by
  intro F
  let B := pw b two
  have hB := pw_one_le hb two
  have boxPaid : Γ ⊢[PRAAx] le (M * B) L := by
    have sub := le_base_pw (a := B) he
    have hR : Γ ⊢[PRAAx] le one (fact r_len) := OrderTactics.factF_one_le _ _
    exact le_trans (mul_le_mul_left M (le_trans sub (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ hR)))) paid
  have hlog := (harmonic_log_numerator_pow_bounds hM hb boxPaid).andE₂
  have hbound := jet_row_above l r_len e B M L period hM hB he len box paid
  ipra_le [F, two] sl hbound + 𝔞 e * sl hlog

theorem scaledJet_row_above (l r_len e b M L E V : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r_len + e))
    (box : Γ ⊢[PRAAx] le (r_len + e) (pw b two))
    (paid : Γ ⊢[PRAAx] le (M * (fact r_len * pw (pw b two) e)) L)
    (unitPrice :
      let F := fact L
      let A := harmonicLogNumerator M b F
      Γ ⊢[PRAAx] le (two * E * A + V + num 4 * E * quo F M) (num 30 * E * A)) :
    Γ ⊢[PRAAx] le (scaledJet M L E V l)
      (scaledJet M L E V r_len + e * (num 30 * E * harmonicLogNumerator M b (fact L))) := by
  let F := fact L
  let A := harmonicLogNumerator M b F
  have hshape := jet_row_above_at_weight l r_len e b M L zero hM hb he len box paid
  have hfac : Γ ⊢[PRAAx] le (harmonicLogNumerator M (fact l) F)
      (harmonicLogNumerator M (fact r_len) F + e * (two * A + num 4 * quo F M)) := by
    ipra_le [jetRow, F, A] sl hshape
  have hjet := mul_le_mul_left E hfac
  have hsize := mul_le_mul_right V len
  have hrow := mul_le_mul_left e unitPrice
  ipra_le [scaledJet, F, A] sl hjet + sl hsize + sl hrow

-- ============================================================================
-- Section 2: Bridge between `sampledWitness` and `ceilingLift` / `prescribedQuotient`
-- ============================================================================

/-- Prescribed signed prime product divided by `sampledWitness`. -/
def sampledQuotient (f_orders : ZT 2) (N U V E S G k H Q R : PTm 1) (c : ZT 1) : PTm 1 :=
  divide (prescribed f_orders (var 0) N) (sampledWitness U V E S G k H Q R c)

theorem sampledWitness_eq_ceilingLift (U V E S G k H Q R : PTm n) (c : ZT n) :
    sampledWitness U V E S G k H Q R c =
      ceilingLift ((G * (num 64 * R)) * E) (sampledLiftOrder U V E S G k H Q R c) := rfl

theorem sampledQuotient_eq_prescribedQuotient
    (f_orders : ZT 2) (N U V E S G k H Q R : PTm 1) (c : ZT 1) :
    sampledQuotient f_orders N U V E S G k H Q R c =
      prescribedQuotient f_orders N ((G * (num 64 * R)) * E)
        (sampledLiftOrder U V E S G k H Q R c) := rfl

-- ============================================================================
-- Section 3: Cubic-mesh volume bound and Gram `upper` specialization
-- ============================================================================

/-- Pure cubic-mesh volume bound for `sampledWitness`, extracting the core of
`OrdinaryQuerySourceVolume.sampled_of_source` and `OrdinaryQuerySourceLift.sourceLift_test`. -/
theorem sampledWitness_sampled_of_cubic_mesh
    (U V X E F_vol S G k H b M_src B_vol L_vol m C K_src A_vol : PTm n) (c : ZT n)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V)
    (hx : Γ ⊢[PRAAx] le one X) (he : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] le one F_vol) (hg : Γ ⊢[PRAAx] le one G)
    (hb : Γ ⊢[PRAAx] le one b) (high : Γ ⊢[PRAAx] le (num 192) M_src)
    (mesh : Γ ⊢[PRAAx] le (num 72) B_vol) (later : Γ ⊢[PRAAx] le (B_vol * succ b) L_vol)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (hK : Γ ⊢[PRAAx] le K_src (m * C))
    (scale : Γ ⊢[PRAAx] A_vol ≐ (X * E * F_vol) * K_src) :
    let Q := sourceCost b M_src m C K_src
    let R := sourceScale b M_src m
    let y := sampledWitness U V E S G k H Q R c
    let d := strictBinaryLength b
    let W := (X * E * F_vol) * (C * (d * d))
    let γ := upper A_vol (harmonicLogNumerator B_vol b (fact L_vol)) (fact L_vol) B_vol m k
    Γ ⊢[PRAAx] nonzero y ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U V E S G k H Q R c ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U V X E F_vol S G k H γ W c := by
  intro Q R y d W γ
  have hpaid := paid_on_mesh b M_src B_vol L_vol m k (X * E * F_vol) C K_src A_vol
    hb high mesh later hm hk hK scale
  have hR : Γ ⊢[PRAAx] le one R := hpaid.andE₁
  have hwit := sampled_witness_bounds U V E S G k H Q R c hu hv he hg hR
  have hy : Γ ⊢[PRAAx] nonzero y := (RationalLogarithmRate.weighted_positive he hwit.andE₁).andE₁
  have hsamp := sampled_of_cost (zabs (numeratorOf y)) (denominatorOf y) U V X E F_vol S G k H γ W
    Q R c hx hf hg hR hpaid.andE₂ hwit.andE₁
  exact .andI hy (.andI hwit.andE₁ hsamp)

/-- Specialization of `sampledLiftOrder_upper` matching the exact `upper` hypothesis
of `GeneralRankGramPriceCancellation.compare_general` with `V := G * (64 * R)`. -/
theorem sampledLiftOrder_gram_upper
    (U_jet V_jet M_jet L E S_wt f J cp cn k P m v G Q R r_prec b : PTm n) (c : ZT n)
    (he : Γ ⊢[PRAAx] le one E) (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (hr : Γ ⊢[PRAAx] le one r_prec) (rank : Γ ⊢[PRAAx] le k r_prec)
    (mesh : Γ ⊢[PRAAx] le r_prec M_jet) (size : Γ ⊢[PRAAx] le S_wt (f * b))
    (count : Γ ⊢[PRAAx] le f (f * b))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r_prec * fact L) * c)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G)))
    (direct : Γ ⊢[PRAAx] under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J E S_wt f zero zero zero cp cn)) :
    let V_coeff := G * (num 64 * R)
    let lift := sampledLiftOrder U_jet V_jet E S_wt G k (P * m * v) Q R c
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V_coeff * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V_coeff * E * (f * b) + num 4))) :=
  sampledLiftOrder_upper U_jet V_jet M_jet (fact L) E S_wt f J cp cn k (P * m * v) G Q R r_prec
    (f * b) c (factorial_positive L) he hg hR hr rank mesh size count center direct

-- ============================================================================
-- Section 4: End-to-end `PRAModel` theorems with automatic `lift` and `upper`
-- ============================================================================

/-- End-to-end `PRAModel` theorem for `sampledQuotient`: discharges `lift`, `upper`,
and witness positivity/cost automatically from the direct jet `under` bound and center
approximation (for arbitrary `(r, v)` with `1 ≤ r` and `5 * v ≤ 6 * r`). -/
theorem sampledQuotient_split_cost_and_gramCross_of_centered {M : PRAModel} {pt : M.V}
    (f_orders : ZT 2)
    (r v K D P S E k c m a b f G Q R_src H J l R_rank t_steps ell a_level B L N : PTm 1)
    (U_jet V_jet M_jet S_wt cp cn r_prec : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2)
    (c_center : ZT 1) (frame : ZT 1)
    (hD : le one D ∈ theory M pt)
    (hB : le one B ∈ theory M pt) (hBL : le (B * N) L ∈ theory M pt)
    (hE : le one E ∈ theory M pt) (hG : le one G ∈ theory M pt)
    (hR : le one R_src ∈ theory M pt) (hK : le one K ∈ theory M pt)
    (hU_jet : le one U_jet ∈ theory M pt) (hV_jet : le one V_jet ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P * fact L) ∈ theory M pt)
    (unit : le one ((G * (num 64 * R_src)) * P * E * f * a) ∈ theory M pt)
    (power : (P ≐ k * S) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (hr_prec : le one r_prec ∈ theory M pt) (hkr : le k r_prec ∈ theory M pt)
    (hmesh_jet : le r_prec M_jet ∈ theory M pt) (hsize_jet : le S_wt (f * b) ∈ theory M pt)
    (hcnt_jet : le f (f * b) ∈ theory M pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G)) ∈ theory M pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J E S_wt f zero zero zero cp cn) ∈ theory M pt)
    (paid_end : endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N ∈ theory M pt)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat D * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D r v P k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D r P k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt)
    (est :
      let V_coeff := G * (num 64 * R_src)
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (K * (V_coeff * D * P * fact L * r) * (S * c * E * a * l + E * m * X))
        (K * (V_coeff * D * P * fact L * r) * S * c * (m * H + num 4 * E * a * fact L) +
          E * S * fact L * allowanceGeneral r v K V_coeff D (fact L) P m a f G Q δ) ∈ theory M pt)
    (lower : zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    let y := sampledWitness U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    let g := sampledQuotient f_orders N U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_orders (var 0) N) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center ⋏
      gramCrossComparison g K frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K frame) ∈ theory M pt := by
  let V_coeff := G * (num 64 * R_src)
  let lift := sampledLiftOrder U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
  have hVE : le one (V_coeff * E) ∈ theory M pt := by
    ipra_derive [hG, hR, hE]
    exact Common.one_le_mul _ _
      (Common.one_le_mul _ _ hG (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hR)) hE
  have hup : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V_coeff * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V_coeff * E * (f * b) + num 4))) ∈ theory M pt := by
    ipra_derive [hE, hG, hR, hr_prec, hkr, hmesh_jet, hsize_jet, hcnt_jet, center, direct]
    exact sampledLiftOrder_gram_upper U_jet V_jet M_jet L E S_wt f J cp cn k P m v G Q R_src
      r_prec b c_center hE hG hR hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct
  have hgc := gramCross_prescribedQuotient_of_centered_general f_orders
    r v K V_coeff D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N
    principalBody selectionBody chargeRow lossBody lift frame
    hD hB hBL hVE hK hr1 h56 pos unit power count width hell paid_end hrows est hup lower
  ipra_derive [hU_jet, hV_jet, hE, hG, hR, hVE, hgc]
  have hwit := sampled_witness_bounds U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    hU_jet hV_jet hE hG hR
  have hsplit := prescribedQuotient_nonzero_and_split f_orders N (V_coeff * E) lift hVE
  exact .andI hsplit.andE₁ (.andI hsplit.andE₂.andE₁ (.andI hsplit.andE₂.andE₂
    (.andI hwit.andE₁ (.andI hgc.andE₂.andE₁ hgc.andE₂.andE₂))))

/-- Variant of `sampledQuotient_split_cost_and_gramCross_of_centered` driven by a
mesh-free scalar near bound and mesh/level-slack balance hypotheses. -/
theorem sampledQuotient_split_cost_and_gramCross_of_scalar_near {M : PRAModel} {pt : M.V}
    (f_orders : ZT 2)
    (r v K D P S E k c m a b f G Q R_src H J l R_rank t_steps ell a_level B L N : PTm 1)
    (U_jet V_jet M_jet S_wt cp cn r_prec : PTm 1)
    (q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack d A_log : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2)
    (c_center : ZT 1) (frame : ZT 1)
    (hD : le one D ∈ theory M pt)
    (hB : le one B ∈ theory M pt) (hBL : le (B * N) L ∈ theory M pt)
    (hE : le one E ∈ theory M pt) (hG : le one G ∈ theory M pt)
    (hR : le one R_src ∈ theory M pt) (hK : le one K ∈ theory M pt)
    (hU_jet : le one U_jet ∈ theory M pt) (hV_jet : le one V_jet ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P * fact L) ∈ theory M pt)
    (unit : le one ((G * (num 64 * R_src)) * P * E * f * a) ∈ theory M pt)
    (power : (P ≐ k * S) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (hr_prec : le one r_prec ∈ theory M pt) (hkr : le k r_prec ∈ theory M pt)
    (hmesh_jet : le r_prec M_jet ∈ theory M pt) (hsize_jet : le S_wt (f * b) ∈ theory M pt)
    (hcnt_jet : le f (f * b) ∈ theory M pt)
    (center : zle (ZT.ofNat (r_prec * fact L) * c_center)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G)) ∈ theory M pt)
    (direct : under U_jet V_jet (M_jet * fact L)
      (diagramPrice M_jet (fact L) J E S_wt f zero zero zero cp cn) ∈ theory M pt)
    (paid_end : endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N ∈ theory M pt)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat D * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D r v P k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D r P k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt)
    (pos_qZ : le one (q * Z) ∈ theory M pt)
    (scale : (K * b ≐ H_mesh * (q * Z) * S * C * U_den) ∈ theory M pt)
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
      (q * Z * (S * c * m * H) + S * Z * R_slack + E * m * b * gp ≐
        q * Z * (S * c * E * a * l + E * m * X) + E * m * b * gn +
          E * S * a * Z * (m * d + num 32 * f * A_log)) ∈ theory M pt)
    (room : le R_slack (f * E * a * (num 4 * fact L + num 32 * A_log)) ∈ theory M pt)
    (scalar :
      let V_coeff := G * (num 64 * R_src)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (num 3 * (V_coeff * D * P * fact L * r) * T + (V_coeff * D * P * fact L * r) * w)
        (num 3 * (V_coeff * D * P * fact L * r) * W +
          num 3 * allowanceGeneral r v K V_coeff D (fact L) P m a f G Q δ) ∈ theory M pt)
    (lower : zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    let y := sampledWitness U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    let g := sampledQuotient f_orders N U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_orders (var 0) N) ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center ⋏
      gramCrossComparison g K frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K frame) ∈ theory M pt := by
  let V_coeff := G * (num 64 * R_src)
  let lift := sampledLiftOrder U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
  have hV : le one V_coeff ∈ theory M pt := by
    ipra_derive [hG, hR]
    exact Common.one_le_mul _ _ hG (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hR)
  have hVE : le one (V_coeff * E) ∈ theory M pt := by
    ipra_derive [hV, hE]
    exact Common.one_le_mul _ _ hV hE
  have hup : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V_coeff * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V_coeff * E * (f * b) + num 4))) ∈ theory M pt := by
    ipra_derive [hE, hG, hR, hr_prec, hkr, hmesh_jet, hsize_jet, hcnt_jet, center, direct]
    exact sampledLiftOrder_gram_upper U_jet V_jet M_jet L E S_wt f J cp cn k P m v G Q R_src
      r_prec b c_center hE hG hR hr_prec hkr hmesh_jet hsize_jet hcnt_jet center direct
  have hgc := gramCross_prescribedQuotient_of_scalar_near_general f_orders
    r v K V_coeff D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N
    q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack d A_log
    principalBody selectionBody chargeRow lossBody lift frame
    hD hB hBL hVE hK hr1 h56 pos unit power count width hell paid_end hrows
    pos_qZ hV scale ht hw hloss mesh_rev paid_err count_eq balance room scalar hup lower
  ipra_derive [hU_jet, hV_jet, hE, hG, hR, hVE, hgc]
  have hwit := sampled_witness_bounds U_jet V_jet E S_wt G k (P * m * v) Q R_src c_center
    hU_jet hV_jet hE hG hR
  have hsplit := prescribedQuotient_nonzero_and_split f_orders N (V_coeff * E) lift hVE
  exact .andI hsplit.andE₁ (.andI hsplit.andE₂.andE₁ (.andI hsplit.andE₂.andE₂
    (.andI hwit.andE₁ (.andI hgc.andE₂.andE₁ hgc.andE₂.andE₂))))

#print axioms jet_row_above
#print axioms jet_row_above_at_weight
#print axioms scaledJet_row_above
#print axioms sampledWitness_eq_ceilingLift
#print axioms sampledQuotient_eq_prescribedQuotient
#print axioms sampledWitness_sampled_of_cubic_mesh
#print axioms sampledLiftOrder_gram_upper
#print axioms sampledQuotient_split_cost_and_gramCross_of_centered
#print axioms sampledQuotient_split_cost_and_gramCross_of_scalar_near

end LeanProofs.IPRA.Analysis.SampledWitnessQuotientComparison
