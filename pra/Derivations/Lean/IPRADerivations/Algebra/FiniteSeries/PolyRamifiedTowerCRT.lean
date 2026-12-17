import IPRADerivations.Algebra.FiniteSeries.PolyRamifiedTowerRing
import IPRADerivations.Algebra.FiniteSeries.HenselQuotientCRT

/-!
# Chinese Remainder Theorem & Primary Splitting for Nilpotent Ramified Towers

Unifies `PolyRamifiedTowerRing` and `HenselQuotientCRT` over any `ModularCoefficients`
and `UnitalCoefficients` with zero `GRH` dependencies:

## Main Definitions & Theorems
- **Section 1 (Constructive Bézout Power Lifting)**:
  `polyUnitAddActPowWit`, `poly_modPow_unit_add_act`,
  `polyBezoutPowLeftU`, `polyBezoutPowLeftV`, `polyBezoutPowU`, `polyBezoutPowV`,
  `polyBezoutPowLeftWit`, `polyBezoutPowWit`,
  `poly_bezout_pow_left`, `poly_bezout_pow`,
  `poly_bezout_pow_left_mod_act`, `poly_bezout_pow_mod_act`,
  `jet_map_polyBezoutPowLeftU`, `jet_map_polyBezoutPowLeftV`,
  `jet_map_polyBezoutPowU`, `jet_map_polyBezoutPowV`.
- **Section 2 (General CRT Splitting of Composition, Nilpotents, Units & Newton Lifting)**:
  `poly_crt_compMod`, `poly_crt_compMod_zero_of_components`,
  `poly_crt_compMod_zero_proj_left`, `poly_crt_compMod_zero_proj_right`,
  `poly_crt_nilpotent_of_components`, `poly_crt_nilpotent_proj_left`,
  `poly_crt_nilpotent_proj_right`, `poly_crt_unit_proj_left`, `poly_crt_unit_proj_right`,
  `poly_crt_newtonRoot`, `poly_crt_newtonInv`,
  `poly_crt_eval_left`, `poly_crt_eval_right`.
- **Section 3 (Primary Hensel Splitting into `polyRamifiedMod` Sub-Towers)**:
  `polyPowSubActWit`, `poly_sub_power_of_sub_act`,
  `polyRamifiedSplitG`, `polyRamifiedSplitH`, `polyRamifiedSplitU`, `polyRamifiedSplitV`,
  `polyRamifiedSplitPertG`, `polyRamifiedSplitPertH`,
  `poly_ramified_primary_split`, `poly_ramified_primary_split_nilp_left`,
  `poly_ramified_primary_split_nilp_right`, `poly_ramifiedMod_crt_split`,
  `poly_padic_ramified_primary_split`.
- **Section 4 (Residue Projection, Tower Roots & Tower Embedding CRT Compatibility)**:
  `poly_ramifiedResProj_crt_left`, `poly_ramifiedResProj_crt_right`,
  `poly_ramifiedResProj_crt`, `poly_ramified_crt_root_split`,
  `poly_ramified_crt_root_combine`, `poly_towerEmbed_crt_proj_left`,
  `poly_towerEmbed_crt_proj_right`, `poly_towerEmbed_crt`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Signum (sg)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Private Arithmetic & Polynomial Helpers -/

omit [Coefficients] in
private theorem prtc_mul_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  ipra_ring

omit [Coefficients] in
private theorem prtc_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem prtc_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (prtc_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

omit [Coefficients] in
private theorem prtc_mul_le_self_left (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a * b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a * one ≐ a) (.eqRefl (a * b))
    (prtc_mul_le_mul_left a one b hb)

omit [Coefficients] in
private theorem prtc_le_two_mul_of_add_one (d c N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + c) N) :
    Γ ⊢[PRAAx] le (two * d) N :=
  le_trans (le_add_right (two * d) c) h

omit [Coefficients] in
private theorem prtc_lt_of_two_mul_add_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] (d + one) + d ≐ two * d + one)
    (le_add_right (d + one) d)) h

omit [Coefficients] in
private theorem prtc_le_two_mul_split_left (d1 d2 D1 D2 N : PTm n)
    (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N) :
    Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N := by
  have hd2 := prtc_mul_le_self_left d2 D2 hD2
  have hstep : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) (two * (d1 * D1 + d2 * D2) + one) :=
    add_le_add_right one
      (prtc_mul_le_mul_left two (d1 * D1 + d2) (d1 * D1 + d2 * D2) (add_le_add_left (d1 * D1) hd2))
  exact le_trans hstep hN

omit [Coefficients] in
private theorem prtc_le_two_mul_split_right (d1 d2 D1 D2 N : PTm n)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N) :
    Γ ⊢[PRAAx] le (two * (d2 * D2 + d1 * D1) + one) N :=
  le_congr (by ipra_ring) (.eqRefl N) hN

omit [Coefficients] in
private theorem prtc_le_one_mul (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  le_trans ha (prtc_mul_le_self_left a b hb)

omit [Coefficients] in
private theorem prtc_le_succ_sum (d1 D1 d2 N : PTm n)
    (_hd1 : Γ ⊢[PRAAx] le one d1) (_hD1 : Γ ⊢[PRAAx] le one D1)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le (d1 * D1 + succ d2) N := by
  have h2 : Γ ⊢[PRAAx] le (d1 * D1 + succ d2) (two * (d1 * D1 + d2) + one) := by
    have hs : Γ ⊢[PRAAx] (d1 * D1 + d2) + one ≐ d1 * D1 + succ d2 := by ipra_ring
    have hr : Γ ⊢[PRAAx] (d1 * D1 + d2) + ((d1 * D1 + d2) + one) ≐ two * (d1 * D1 + d2) + one := by
      ipra_ring
    exact le_congr hs hr (le_add_left ((d1 * D1 + d2) + one) (d1 * D1 + d2))
  exact le_trans h2 h

omit [Coefficients] in
private theorem prtc_le_two_d2_add_d1D1_two (d1 d2 D1 N : PTm n)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hD1 : Γ ⊢[PRAAx] le one D1)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le (two * d2 + d1 * D1 + two) N := by
  have h1 : Γ ⊢[PRAAx] le one (d1 * D1) := prtc_le_one_mul d1 D1 hd1 hD1
  have h2 : Γ ⊢[PRAAx] le (two * d2 + d1 * D1 + two) (two * (d1 * D1 + d2) + one) := by
    have hl : Γ ⊢[PRAAx] (two * d2 + d1 * D1 + one) + one ≐ two * d2 + d1 * D1 + two := by
      ipra_ring
    have hr : Γ ⊢[PRAAx] (two * d2 + d1 * D1 + one) + (d1 * D1) ≐ two * (d1 * D1 + d2) + one := by
      ipra_ring
    exact le_congr hl hr (add_le_add_left (two * d2 + d1 * D1 + one) h1)
  exact le_trans h2 h

omit [Coefficients] in
private theorem prtc_sub_step_le_pow (d2 a m N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d2 + a * succ m + two) N) :
    Γ ⊢[PRAAx] le (two * d2 + a * m + two) N := by
  have hm : Γ ⊢[PRAAx] le (two * d2 + a * m + two) (two * d2 + a * succ m + two) := by
    have hr : Γ ⊢[PRAAx] (two * d2 + a * m + two) + a ≐ two * d2 + a * succ m + two := by ipra_ring
    exact le_congr (.eqRefl _) hr (le_add_right _ a)
  exact le_trans hm h

omit [Coefficients] in
private theorem prtc_le_d_monus (d1 D1 d2 N : PTm n)
    (hD1 : Γ ⊢[PRAAx] le one D1)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le d1 (monus N d2) := by
  have hsum : Γ ⊢[PRAAx] le (d1 + d2) N := by
    have h1 : Γ ⊢[PRAAx] le d1 (d1 * D1) := prtc_mul_le_self_left d1 D1 hD1
    have h2 : Γ ⊢[PRAAx] le (d1 + d2) (d1 * D1 + d2) := add_le_add_right d2 h1
    have hre : Γ ⊢[PRAAx] (d1 * D1 + d2) + (d1 * D1 + d2) ≐ two * (d1 * D1 + d2) := by ipra_ring
    have h3 : Γ ⊢[PRAAx] le (d1 * D1 + d2) (two * (d1 * D1 + d2) + one) :=
      le_trans (le_add_right _ (d1 * D1 + d2))
        (le_congr hre.eqSymm (.eqRefl _) (le_add_right (two * (d1 * D1 + d2)) one))
    exact le_trans h2 (le_trans h3 h)
  have hd2 : Γ ⊢[PRAAx] le d2 N := le_trans (le_add_left d2 d1) hsum
  have had : Γ ⊢[PRAAx] d2 + monus N d2 ≐ N := prtc_add_monus d2 N hd2
  ipra_le! with [hsum, had]

omit [Coefficients] in
private theorem prtc_le_double_of_one (d1 d2 D1 N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le (two * (d1 * D1 + d2)) N :=
  prtc_le_two_mul_of_add_one (d1 * D1 + d2) one N h

omit [Coefficients] in
private theorem prtc_le_two_d2_d1_one (d1 d2 D1 N : PTm n)
    (hD1 : Γ ⊢[PRAAx] le one D1)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ d1)) N := by
  have hl : Γ ⊢[PRAAx] two * d2 + d1 + one ≐ (d2 + zero) + (d2 + succ d1) := by ipra_ring
  have hr : Γ ⊢[PRAAx] two * (d1 * D1 + d2) + one ≐ two * d2 + two * (d1 * D1) + one := by ipra_ring
  have h1 := prtc_mul_le_self_left d1 D1 hD1
  have hdbl : Γ ⊢[PRAAx] le (d1 * D1) (two * (d1 * D1)) :=
    le_congr (.eqRefl (d1 * D1)) (by ipra_ring : Γ ⊢[PRAAx] d1 * D1 + d1 * D1 ≐ two * (d1 * D1))
      (le_add_right (d1 * D1) (d1 * D1))
  have hmid : Γ ⊢[PRAAx] le (two * d2 + d1 + one) (two * d2 + two * (d1 * D1) + one) :=
    add_le_add_right one (add_le_add_left (two * d2) (le_trans h1 hdbl))
  exact le_trans (le_congr hl (.eqRefl _) hmid) (le_congr hr (.eqRefl N) h)

omit [Coefficients] in
private theorem prtc_le_two_d2_d1D1_one (d1 d2 D1 N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ (d1 * D1))) N := by
  have hl : Γ ⊢[PRAAx] two * d2 + d1 * D1 + one ≐ (d2 + zero) + (d2 + succ (d1 * D1)) := by
    ipra_ring
  have hr : Γ ⊢[PRAAx] two * (d1 * D1 + d2) + one ≐ two * d2 + two * (d1 * D1) + one := by ipra_ring
  have hdbl : Γ ⊢[PRAAx] le (d1 * D1) (two * (d1 * D1)) :=
    le_congr (.eqRefl (d1 * D1)) (by ipra_ring : Γ ⊢[PRAAx] d1 * D1 + d1 * D1 ≐ two * (d1 * D1))
      (le_add_right (d1 * D1) (d1 * D1))
  have hmid : Γ ⊢[PRAAx] le (two * d2 + d1 * D1 + one) (two * d2 + two * (d1 * D1) + one) :=
    add_le_add_right one (add_le_add_left (two * d2) hdbl)
  exact le_trans (le_congr hl (.eqRefl _) hmid) (le_congr hr (.eqRefl N) h)

omit [Coefficients] in
private theorem prtc_le_d2_d1D1 (d1 d2 D1 N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N) :
    Γ ⊢[PRAAx] le (d2 + d1 * D1) N := by
  have hr : Γ ⊢[PRAAx] two * (d1 * D1 + d2) + one ≐ (d2 + d1 * D1) + (d2 + d1 * D1 + one) := by
    ipra_ring
  exact le_trans (le_add_right (d2 + d1 * D1) (d2 + d1 * D1 + one))
    (le_congr hr (.eqRefl N) h)

private theorem prtc_trunc_act_comm [ModularCoefficients] [UnitalCoefficients]
    (q F R S N z A d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z A) d ≐
      jetAct q F R S N z (polyTrunc q F N A d) := by
  have pos := le_trans Common.one_le_two hq
  refine poly_eq_of_entries q F N _ _ (poly_trunc_red q F N _ d pos) (poly_act_red q F R S N z _ pos) ?_
  ipra_enter [hi] with [pos, hF] using [subst_polyTrunc, subst_jetAct]
  ipra_scope i sh Δ shifting [q, F, R, S, N, z, A, d]
  refine (poly_trunc_at q' F' N' (jetAct q' F' R' S' N' z' A') d' i hi).eqTrans ?_
  refine (scalar_right_congr q' F' (sg (monus d' i))
    (jet_act_at q' F' R' S' N' z' A' i hi)).eqTrans ?_
  refine (coeff_scalar_right q' F' R' S' (sg (monus d' i)) z' (entry A' i) pos hF).eqSymm.eqTrans ?_
  exact (mul_pair_congr q' F' R' S' (.eqRefl z')
    (poly_trunc_at q' F' N' A' d' i hi).eqSymm).eqTrans
    (jet_act_at q' F' R' S' N' z' (polyTrunc q' F' N' A' d') i hi).eqSymm

private theorem prtc_jet_power_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetMul q F R S N A B) m ≐
      jetMul q F R S N (jetPower q F R S N A m) (jetPower q F R S N B m) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_jetPower, subst_jetMul]
  · refine (jet_power_zero q F R S N _).eqTrans ?_
    exact (poly_unit_mul_of_red q F R S N (jetUnit q F R S N) hq hF hR
      (jet_unit_one q F R S N hq hF hR)).eqSymm.eqTrans
      (jet_mul_congr q F R S N (jet_power_zero q F R S N A).eqSymm
        (jet_power_zero q F R S N B).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR] using [subst_jetPower, subst_jetMul]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, A, B]
    let Am := jetPower q' F' R' S' N' A' m'
    let Bm := jetPower q' F' R' S' N' B' m'
    refine (jet_power_succ q' F' R' S' N' (jetMul q' F' R' S' N' A' B') m').eqTrans ?_
    refine (jet_mul_congr q' F' R' S' N' ih (.eqRefl _)).eqTrans ?_
    refine (jet_mul_assoc q' F' R' S' N' Am Bm (jetMul q' F' R' S' N' A' B') hq hF hR).eqTrans ?_
    have hmid : Δ ⊢[PRAAx] jetMul q' F' R' S' N' Bm (jetMul q' F' R' S' N' A' B') ≐
        jetMul q' F' R' S' N' A' (jetMul q' F' R' S' N' Bm B') :=
      (jet_mul_assoc q' F' R' S' N' Bm A' B' hq hF hR).eqSymm.eqTrans
        ((jet_mul_congr q' F' R' S' N' (jet_mul_comm q' F' R' S' N' Bm A' pos hF) (.eqRefl B')).eqTrans
          (jet_mul_assoc q' F' R' S' N' A' Bm B' hq hF hR))
    refine (jet_mul_congr q' F' R' S' N' (.eqRefl Am) hmid).eqTrans ?_
    refine (jet_mul_assoc q' F' R' S' N' Am A' (jetMul q' F' R' S' N' Bm B') hq hF hR).eqSymm.eqTrans ?_
    exact jet_mul_congr q' F' R' S' N'
      (jet_power_succ q' F' R' S' N' A' m').eqSymm
      (jet_power_succ q' F' R' S' N' B' m').eqSymm

private theorem prtc_modPow_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetUnit q F R S N) m ≐ jetUnit q F R S N := by
  ipra_induct m using [subst_polyModPow, subst_jetUnit]
  · exact poly_modPow_zero_of_one q F R S N G d (jetUnit q F R S N) hq hF hR hG hd
  · ipra_step [ih] with [hq, hF, hR, hG, hd] using [subst_polyModPow, subst_jetUnit]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d]
    exact (poly_modPow_succ q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') m').eqTrans
      ((poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
        ((poly_modMul_unit_left q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') hq hF hR hG hd).eqTrans
          (poly_mod_unit q' F' R' S' N' G' d' hq hF hR hG hd)))

private theorem prtc_sub_monic_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A B d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] polyMonic q F R S N A d)
    (hB : Γ ⊢[PRAAx] polyMonic q F R S N B d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N A B) d ≐ polySub q F N A B := by
  have pos := le_trans Common.one_le_two hq
  have hAred := poly_red_of_trunc q F N A (succ d) pos hA.andE₂.andE₁
  have hBred := poly_red_of_trunc q F N B (succ d) pos hB.andE₂.andE₁
  refine poly_trunc_of_red_deg q F N _ d pos
    (poly_add_red q F N A (polyNeg q F N B) pos hAred (poly_neg_red q F N B pos)) ?_
  unfold polyDegLt
  ipra_enter [hi, hdi] with [pos, hq, hF, hR, hA, hB] using [subst_polySub, subst_jetAdd, subst_polyNeg, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, R, S, N, A, B, d]
  have hat := poly_sub_at q' F' N' A' B' i hi
  ipra_cases (lt_or_eq_of_le hdi) as [hlt, heq] with [pos, hq, hF, hR, hA, hB, hi, hat]
  · have hzA := poly_entry_zero_of_trunc q' F' N' A' (succ d') i pos hA.andE₂.andE₁ hi hlt
    have hzB := poly_entry_zero_of_trunc q' F' N' B' (succ d') i pos hB.andE₂.andE₁ hi hlt
    exact hat.eqTrans
      ((sum_congr q' F' hzA ((coeffNeg_congr q' F' hzB).eqTrans (scalar_zero_vec q' F' (pred q')))).eqTrans
        (empty_add_empty q' F'))
  · have heA : _ ⊢[PRAAx] entry A' i ≐ coeffUnit q' F' R' S' :=
      (entry_congr (.eqRefl A') heq.eqSymm).eqTrans hA.andE₂.andE₂
    have heB : _ ⊢[PRAAx] entry B' i ≐ coeffUnit q' F' R' S' :=
      (entry_congr (.eqRefl B') heq.eqSymm).eqTrans hB.andE₂.andE₂
    have hunit_red : _ ⊢[PRAAx]
        coeffScale q' F' one (coeffUnit q' F' R' S') ≐ coeffUnit q' F' R' S' :=
      (scalar_right_congr q' F' one (unit_square q' F' R' S' hq hF hR).eqSymm).eqTrans
        ((one_product q' F' R' S' (coeffUnit q' F' R' S') (coeffUnit q' F' R' S') pos).eqTrans
          (unit_square q' F' R' S' hq hF hR))
    have hneg_u : _ ⊢[PRAAx] coeffAdd q' F' (coeffUnit q' F' R' S')
        (coeffNeg q' F' (coeffUnit q' F' R' S')) ≐ coeffZero q' F' :=
      coeff_add_neg_of_red q' F' (coeffUnit q' F' R' S') pos hunit_red
    exact hat.eqTrans ((sum_congr q' F' heA (coeffNeg_congr q' F' heB)).eqTrans hneg_u)

private theorem prtc_poly_modPow_eq_mod_power_of_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N H d2 A a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (_hd2 : Γ ⊢[PRAAx] le one d2)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ a) ≐ A)
    (hdeg : Γ ⊢[PRAAx] le (two * d2 + a * m + two) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N H d2 A m ≐
      polyMod q F R S N H d2 (jetPower q F R S N A m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (two * d2 + a * m + two) N ⟶
      polyModPow q F R S N H d2 A m ≐ polyMod q F R S N H d2 (jetPower q F R S N A m) := by
    ipra_induct m using [subst_polyModPow, subst_polyMod, subst_jetPower]
    · ipra_enter [_h0] with [hq, hF, hR, hH] using [subst_polyModPow, subst_polyMod, subst_jetPower]
      exact (poly_modPow_zero q F R S N H d2 A).eqTrans
        (poly_mod_congr q F R S N H d2 (jet_power_zero q F R S N A).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hH, hA] using [subst_polyModPow, subst_polyMod, subst_jetPower]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, H, d2, A, a]
      have hre_sum : Δ ⊢[PRAAx]
          (d2' + succ (a' * m')) + (d2' + succ a') ≐ two * d2' + a' * succ m' + two := by
        ipra_ring
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hH, hA, hre_sum]
        using [subst_polyModPow, subst_polyMod, subst_jetPower]
      have hprev : _ ⊢[PRAAx] polyModPow q' F' R' S' N' H' d2' A' m' ≐
          polyMod q' F' R' S' N' H' d2' (jetPower q' F' R' S' N' A' m') :=
        ih.impE (prtc_sub_step_le_pow d2' a' m' N' hm')
      let Am := jetPower q' F' R' S' N' A' m'
      have hAm_tr : _ ⊢[PRAAx] polyTrunc q' F' N' Am (d2' + succ (a' * m')) ≐ Am :=
        poly_trunc_mono q' F' N' Am (succ (a' * m')) (d2' + succ (a' * m')) pos
          (poly_trunc_power_succ q' F' R' S' N' A' a' m' hq hF hR hA)
          (le_add_left (succ (a' * m')) d2')
      have hA_tr : _ ⊢[PRAAx] polyTrunc q' F' N' A' (d2' + succ a') ≐ A' :=
        poly_trunc_mono q' F' N' A' (succ a') (d2' + succ a') pos hA
          (le_add_left (succ a') d2')
      have hsum := le_congr hre_sum.eqSymm (.eqRefl N') hm'
      have hPow_eq : _ ⊢[PRAAx] polyModPow q' F' R' S' N' H' d2' A' (succ m') ≐
          polyModMul q' F' R' S' N' H' d2' Am A' :=
        (poly_modPow_succ q' F' R' S' N' H' d2' A' m').eqTrans
          ((poly_modMul_congr q' F' R' S' N' H' d2' hprev (.eqRefl A')).eqTrans
            (poly_modMul_mod_left q' F' R' S' N' H' d2' Am A' hq hF hR hH))
      have hmul := poly_mod_mul_eq_modMul q' F' R' S' N' H' d2' Am A' (succ (a' * m')) (succ a')
        hq hF hR hH hAm_tr hA_tr hsum
      exact hPow_eq.eqTrans (hmul.eqSymm.eqTrans
        (poly_mod_congr q' F' R' S' N' H' d2' (jet_power_succ q' F' R' S' N' A' m').eqSymm))
  exact himp.impE hdeg

private theorem prtc_sub_eq_of_sub_eq_add_neg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hC : Γ ⊢[PRAAx] jetScale q F N one C ≐ C)
    (h : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) A ≐ jetAdd q F N B (polyNeg q F N C)) :
    Γ ⊢[PRAAx] polySub q F N (jetAdd q F N A B) (jetUnit q F R S N) ≐ C := by
  have pos := le_trans Common.one_le_two hq
  have hunit := jet_unit_one q F R S N hq hF hR
  have hneg_l : Γ ⊢[PRAAx] polyNeg q F N (polySub q F N (jetUnit q F R S N) A) ≐
      polySub q F N A (jetUnit q F R S N) :=
    poly_neg_sub q F N (jetUnit q F R S N) A pos hA
  have hneg_r : Γ ⊢[PRAAx] polyNeg q F N (jetAdd q F N B (polyNeg q F N C)) ≐
      polySub q F N C B :=
    (poly_neg_add q F N B (polyNeg q F N C) pos).eqTrans
      ((jet_add_congr q F N (.eqRefl (polyNeg q F N B)) (poly_neg_neg q F N C pos hC)).eqTrans
        (jet_add_comm q F N (polyNeg q F N B) C))
  have hAC : Γ ⊢[PRAAx] polySub q F N A (jetUnit q F R S N) ≐ polySub q F N C B :=
    hneg_l.eqSymm.eqTrans ((poly_neg_congr q F N h).eqTrans hneg_r)
  have hre : Γ ⊢[PRAAx] polySub q F N (jetAdd q F N A B) (jetUnit q F R S N) ≐
      jetAdd q F N (polySub q F N A (jetUnit q F R S N)) B :=
    (jet_add_assoc q F N A B (polyNeg q F N (jetUnit q F R S N)) pos).eqTrans
      ((jet_add_congr q F N (.eqRefl A)
        (jet_add_comm q F N B (polyNeg q F N (jetUnit q F R S N)))).eqTrans
        (jet_add_assoc q F N A (polyNeg q F N (jetUnit q F R S N)) B pos).eqSymm)
  exact hre.eqTrans ((jet_add_congr q F N hAC (.eqRefl B)).eqTrans
    (poly_sub_add_cancel q F N C B pos hC hB))

/-! ## Section 1: Constructive Bézout Power Lifting -/

private def polyUnitAddActPowWitData (q F R S N G d z B : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d z))) B
omit [Coefficients] in
ipra_subst polyUnitAddActPowWitData

private def polyUnitAddActPowWitStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let NG := fstT (sndT L)
  jetZero (fstT qF) (sndT qF) (fstT NG)

private def polyUnitAddActPowWitStep : PTm 3 :=
  let P := var 2
  let W := var 1
  let L := fstT P
  let B := sndT P
  let qF := fstT (fstT L)
  let RS := sndT (fstT L)
  let NG := fstT (sndT L)
  let dz := sndT (sndT L)
  let q := fstT qF
  let F := sndT qF
  let R := fstT RS
  let S := sndT RS
  let N := fstT NG
  let G := sndT NG
  let d := fstT dz
  let z := sndT dz
  let prod := polyModMul q F R S N G d W B
  polyMod q F R S N G d (jetAdd q F N (jetAdd q F N W B) (jetAct q F R S N z prod))

/-- Binomial remainder witness `W_m` satisfying `(1 + z·B)^m ≡ 1 + z·W_m (mod G, T^N)`. -/
def polyUnitAddActPowWit (q F R S N G d z B m : PTm n) : PTm n :=
  ap2 (rec2 polyUnitAddActPowWitStart polyUnitAddActPowWitStep) m
    (polyUnitAddActPowWitData q F R S N G d z B)
omit [Coefficients] in
ipra_subst polyUnitAddActPowWit [subst_ap2, subst_polyUnitAddActPowWitData]

theorem poly_unitAddActPowWit_congr (q F R S N G d z : PTm n) {B B' m m' : PTm n}
    (hB : Γ ⊢[PRAAx] B ≐ B') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyUnitAddActPowWit q F R S N G d z B m ≐
      polyUnitAddActPowWit q F R S N G d z B' m' := by
  ipra_congr (polyUnitAddActPowWit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
      .eqRefl z, hB, hm]

theorem poly_unitAddActPowWit_zero (q F R S N G d z B : PTm n) :
    Γ ⊢[PRAAx] polyUnitAddActPowWit q F R S N G d z B zero ≐ jetZero q F N := by
  refine (rec2_zero polyUnitAddActPowWitStart polyUnitAddActPowWitStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyUnitAddActPowWitStart (polyUnitAddActPowWitData q F R S N G d z B) ≐ _
  ipra_eval [inst1, polyUnitAddActPowWitStart, polyUnitAddActPowWitData, subst_jetZero]

theorem poly_unitAddActPowWit_succ (q F R S N G d z B m : PTm n) :
    Γ ⊢[PRAAx] polyUnitAddActPowWit q F R S N G d z B (succ m) ≐
      polyMod q F R S N G d
        (jetAdd q F N (jetAdd q F N (polyUnitAddActPowWit q F R S N G d z B m) B)
          (jetAct q F R S N z (polyModMul q F R S N G d (polyUnitAddActPowWit q F R S N G d z B m) B))) := by
  refine (rec2_succ polyUnitAddActPowWitStart polyUnitAddActPowWitStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyUnitAddActPowWitStep m
    (polyUnitAddActPowWit q F R S N G d z B m)
    (polyUnitAddActPowWitData q F R S N G d z B) ≐ _
  ipra_eval [polyUnitAddActPowWitStep, polyUnitAddActPowWitData,
    subst_polyMod, subst_jetAdd, subst_jetAct, subst_polyModMul]

theorem poly_unitAddActPowWit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyUnitAddActPowWit q F R S N G d z B m) d ≐
      polyUnitAddActPowWit q F R S N G d z B m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_unitAddActPowWit_congr q F R S N G d z (.eqRefl B) hz).eqTrans
        (poly_unitAddActPowWit_zero q F R S N G d z B)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_unitAddActPowWit_congr q F R S N G d z (.eqRefl B) hz).eqTrans
        (poly_unitAddActPowWit_zero q F R S N G d z B)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_unitAddActPowWit_congr q F R S N G d z (.eqRefl B) hs).eqTrans
        (poly_unitAddActPowWit_succ q F R S N G d z B (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_unitAddActPowWit_congr q F R S N G d z (.eqRefl B) hs).eqTrans
        (poly_unitAddActPowWit_succ q F R S N G d z B (pred m))).eqSymm

theorem poly_modPow_unit_add_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d
        (jetAdd q F N (jetUnit q F R S N) (jetAct q F R S N z B)) m ≐
      jetAdd q F N (jetUnit q F R S N)
        (jetAct q F R S N z (polyUnitAddActPowWit q F R S N G d z B m)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_jetAdd, subst_jetUnit, subst_jetAct,
    subst_polyUnitAddActPowWit]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine (poly_add_zero q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR)).eqSymm.eqTrans ?_
    exact jet_add_congr q F N (.eqRefl (jetUnit q F R S N))
      ((poly_act_zero_poly q F R S N z pos).eqSymm.eqTrans
        (jet_act_congr q F R S N (.eqRefl z) (poly_unitAddActPowWit_zero q F R S N G d z B).eqSymm))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd] using
      [subst_polyModPow, subst_jetAdd, subst_jetUnit, subst_jetAct, subst_polyUnitAddActPowWit]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, z, B]
    let W := polyUnitAddActPowWit q' F' R' S' N' G' d' z' B' m'
    let X := jetAdd q' F' N' (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' B')
    let mB := polyMod q' F' R' S' N' G' d' B'
    let prod := polyModMul q' F' R' S' N' G' d' W B'
    have h1X : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') X ≐
        jetAdd q' F' N' (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' mB) :=
      (poly_modMul_unit_left q' F' R' S' N' G' d' X hq hF hR hG hd).eqTrans
        ((poly_mod_add q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' B')
          hq hF hR hG).eqTrans
          (jet_add_congr q' F' N'
            (poly_mod_unit q' F' R' S' N' G' d' hq hF hR hG hd)
            (poly_mod_act q' F' R' S' N' G' d' z' B' hq hF hR hG)))
    have hW1 : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' W (jetUnit q' F' R' S' N') ≐ W :=
      (poly_modMul_unit_right q' F' R' S' N' G' d' W hq hF hR hG hd).eqTrans
        (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' W hq hF hR hG
          (poly_unitAddActPowWit_trunc q' F' R' S' N' G' d' z' B' m' hq hF hR hG))
    have hWzB : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' W (jetAct q' F' R' S' N' z' B') ≐
        jetAct q' F' R' S' N' z' prod :=
      (poly_modMul_comm q' F' R' S' N' G' d' W (jetAct q' F' R' S' N' z' B') hq hF).eqTrans
        ((poly_modMul_act_left q' F' R' S' N' G' d' z' B' W hq hF hR hG).eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl z') (poly_modMul_comm q' F' R' S' N' G' d' B' W hq hF)))
    have hzWX : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' (jetAct q' F' R' S' N' z' W) X ≐
        jetAct q' F' R' S' N' z' (jetAdd q' F' N' W (jetAct q' F' R' S' N' z' prod)) :=
      (poly_modMul_act_left q' F' R' S' N' G' d' z' W X hq hF hR hG).eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl z')
          ((poly_modMul_add_right q' F' R' S' N' G' d' W
            (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' B') hq hF hR hG).eqTrans
            (jet_add_congr q' F' N' hW1 hWzB)))
    have htail_eq : Δ ⊢[PRAAx]
        jetAdd q' F' N' mB (jetAdd q' F' N' W (jetAct q' F' R' S' N' z' prod)) ≐
        polyUnitAddActPowWit q' F' R' S' N' G' d' z' B' (succ m') := by
      have hcomm : Δ ⊢[PRAAx]
          jetAdd q' F' N' mB (jetAdd q' F' N' W (jetAct q' F' R' S' N' z' prod)) ≐
          jetAdd q' F' N' (jetAdd q' F' N' W mB) (jetAct q' F' R' S' N' z' prod) :=
        (jet_add_assoc q' F' N' mB W (jetAct q' F' R' S' N' z' prod) pos).eqSymm.eqTrans
          (jet_add_congr q' F' N' (jet_add_comm q' F' N' mB W) (.eqRefl _))
      have hmod_step : Δ ⊢[PRAAx]
          polyMod q' F' R' S' N' G' d' (jetAdd q' F' N' (jetAdd q' F' N' W B') (jetAct q' F' R' S' N' z' prod)) ≐
          jetAdd q' F' N' (jetAdd q' F' N' W mB) (jetAct q' F' R' S' N' z' prod) :=
        (poly_mod_add q' F' R' S' N' G' d' (jetAdd q' F' N' W B') (jetAct q' F' R' S' N' z' prod)
          hq hF hR hG).eqTrans
          (jet_add_congr q' F' N'
            ((poly_mod_add q' F' R' S' N' G' d' W B' hq hF hR hG).eqTrans
              (jet_add_congr q' F' N'
                (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' W hq hF hR hG
                  (poly_unitAddActPowWit_trunc q' F' R' S' N' G' d' z' B' m' hq hF hR hG))
                (.eqRefl mB)))
            ((poly_mod_act q' F' R' S' N' G' d' z' prod hq hF hR hG).eqTrans
              (jet_act_congr q' F' R' S' N' (.eqRefl z')
                (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' prod hq hF hR hG
                  (poly_modMul_trunc q' F' R' S' N' G' d' W B' hq hF hR hG)))))
      exact hcomm.eqTrans (hmod_step.eqSymm.eqTrans
        (poly_unitAddActPowWit_succ q' F' R' S' N' G' d' z' B' m').eqSymm)
    refine (poly_modPow_succ q' F' R' S' N' G' d' X m').eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl X)).eqTrans ?_
    refine (poly_modMul_add_left q' F' R' S' N' G' d'
      (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' W) X hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q' F' N' h1X hzWX).eqTrans ?_
    refine (jet_add_assoc q' F' N' (jetUnit q' F' R' S' N') (jetAct q' F' R' S' N' z' mB)
      (jetAct q' F' R' S' N' z' (jetAdd q' F' N' W (jetAct q' F' R' S' N' z' prod))) pos).eqTrans ?_
    exact jet_add_congr q' F' N' (.eqRefl (jetUnit q' F' R' S' N'))
      ((poly_act_add_poly q' F' R' S' N' z' mB (jetAdd q' F' N' W (jetAct q' F' R' S' N' z' prod)) pos).eqSymm.eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl z') htail_eq))

/-- One-sided Bézout power cofactor `U1 = U^{D1} (mod H)` for `U1 · G^{D1} + V1 · H = 1`. -/
def polyBezoutPowLeftU (q F R S N H d2 U D1 : PTm n) : PTm n :=
  polyModPow q F R S N H d2 U D1
omit [Coefficients] in
ipra_subst polyBezoutPowLeftU [subst_polyModPow]

/-- Complementary one-sided Bézout cofactor `V1` satisfying `U1 · G^{D1} + V1 · H = 1`. -/
def polyBezoutPowLeftV (q F R S N G H d2 U D1 : PTm n) : PTm n :=
  polyModQuot q F R S N H d2
    (polySub q F N (jetUnit q F R S N)
      (jetMul q F R S N (polyBezoutPowLeftU q F R S N H d2 U D1) (jetPower q F R S N G D1)))
omit [Coefficients] in
ipra_subst polyBezoutPowLeftV
  [subst_polyModQuot, subst_polySub, subst_jetUnit, subst_jetMul,
    subst_polyBezoutPowLeftU, subst_jetPower]

/-- Two-sided Bézout power cofactor `U2` for `U2 · G^{D1} + V2 · H^{D2} = 1`. -/
def polyBezoutPowU (q F R S N G H d1 d2 U D1 D2 : PTm n) : PTm n :=
  polyBezoutPowLeftV q F R S N H (jetPower q F R S N G D1) (d1 * D1)
    (polyBezoutPowLeftV q F R S N G H d2 U D1) D2
omit [Coefficients] in
ipra_subst polyBezoutPowU [subst_polyBezoutPowLeftV, subst_jetPower, PTm.subst_mul]

/-- Two-sided Bézout power cofactor `V2` for `U2 · G^{D1} + V2 · H^{D2} = 1`. -/
def polyBezoutPowV (q F R S N G H d1 d2 U D1 D2 : PTm n) : PTm n :=
  polyBezoutPowLeftU q F R S N (jetPower q F R S N G D1) (d1 * D1)
    (polyBezoutPowLeftV q F R S N G H d2 U D1) D2
omit [Coefficients] in
ipra_subst polyBezoutPowV [subst_polyBezoutPowLeftU, subst_polyBezoutPowLeftV, subst_jetPower, PTm.subst_mul]

/-- One-sided mod-`z` Bézout power error witness. -/
def polyBezoutPowLeftWit (q F R S N H d2 z B0 D1 : PTm n) : PTm n :=
  polyUnitAddActPowWit q F R S N H d2 z (polyMod q F R S N H d2 B0) D1
omit [Coefficients] in
ipra_subst polyBezoutPowLeftWit [subst_polyUnitAddActPowWit, subst_polyMod]

/-- Two-sided mod-`z` Bézout power error witness for `(U2 · G0^{D1} + V2 · H0^{D2}) - 1 = z · W`. -/
def polyBezoutPowWit (q F R S N G0 H0 d1 d2 z B0 D1 D2 : PTm n) : PTm n :=
  polyBezoutPowLeftWit q F R S N (jetPower q F R S N G0 D1) (d1 * D1) z
    (polyBezoutPowLeftWit q F R S N H0 d2 z B0 D1) D2
omit [Coefficients] in
ipra_subst polyBezoutPowWit
  [subst_polyBezoutPowLeftWit, subst_jetPower, PTm.subst_mul]

theorem poly_bezout_pow_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 U V D1 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2) (hD1 : Γ ⊢[PRAAx] le one D1)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    let U1 := polyBezoutPowLeftU q F R S N H d2 U D1
    let V1 := polyBezoutPowLeftV q F R S N G H d2 U D1
    Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1 ⋏
      polyTrunc q F N V1 (d1 * D1) ≐ V1 ⋏
      jetAdd q F N (jetMul q F R S N U1 (jetPower q F R S N G D1)) (jetMul q F R S N V1 H) ≐
        jetUnit q F R S N := by
  intro U1 V1
  have pos := le_trans Common.one_le_two hq
  have h2d2 : Γ ⊢[PRAAx] le (two * d2) N :=
    le_trans (prtc_mul_le_mul_left two d2 (d1 * D1 + d2) (le_add_left d2 (d1 * D1)))
      (prtc_le_two_mul_of_add_one (d1 * D1 + d2) one N hN)
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _)
    (prtc_lt_of_two_mul_add_one (d1 * D1 + d2) N hN)
  have hGD1_mon := poly_monic_power q F R S N G d1 D1 hq hF hR hN0 hG
    (le_trans (Common.succ_le_succ (le_add_right (d1 * D1) d2))
      (prtc_lt_of_two_mul_add_one (d1 * D1 + d2) N hN))
  have hGD1_tr := hGD1_mon.andE₂.andE₁
  have hU1_tr : Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1 :=
    poly_modPow_trunc q F R S N H d2 U D1 hq hF hR hH
  have hUG_mod : Γ ⊢[PRAAx] polyMod q F R S N H d2 (jetMul q F R S N U G) ≐ jetUnit q F R S N := by
    have hV_m : Γ ⊢[PRAAx] polyTrunc q F N V (monus N d2) ≐ V :=
      poly_trunc_mono q F N V d1 (monus N d2) pos hV (prtc_le_d_monus d1 D1 d2 N hD1 hN)
    have hVH_zero := poly_mod_mul_left_zero q F R S N H d2 V hq hF hR hH hV_m
    have hsum_mod := (poly_mod_add q F R S N H d2 (jetMul q F R S N U G) (jetMul q F R S N V H)
      hq hF hR hH).eqSymm.eqTrans
      ((poly_mod_congr q F R S N H d2 hBez).eqTrans (poly_mod_unit q F R S N H d2 hq hF hR hH hd2))
    have hUG_red := poly_mod_red q F R S N H d2 (jetMul q F R S N U G) hq hF hR hH
    exact (poly_add_zero q F N _ pos hUG_red).eqSymm.eqTrans
      ((jet_add_congr q F N (.eqRefl _) hVH_zero.eqSymm).eqTrans hsum_mod)
  have hpow_1 : Γ ⊢[PRAAx] polyModPow q F R S N H d2 (jetMul q F R S N U G) D1 ≐ jetUnit q F R S N :=
    (poly_modPow_mod_arg q F R S N H d2 (jetMul q F R S N U G) D1 hq hF hR hH).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N H d2 hUG_mod (.eqRefl D1)).eqTrans
        (prtc_modPow_unit q F R S N H d2 D1 hq hF hR hH hd2))
  have hU_pad : Γ ⊢[PRAAx] polyTrunc q F N U (d2 + zero) ≐ U :=
    (poly_trunc_congr q F N (.eqRefl U) (by ipra_ring : Γ ⊢[PRAAx] d2 + zero ≐ d2)).eqTrans hU
  have hU1_pad : Γ ⊢[PRAAx] polyTrunc q F N U1 (d2 + zero) ≐ U1 :=
    (poly_trunc_congr q F N (.eqRefl U1) (by ipra_ring : Γ ⊢[PRAAx] d2 + zero ≐ d2)).eqTrans hU1_tr
  have hG_pad : Γ ⊢[PRAAx] polyTrunc q F N G (d2 + succ d1) ≐ G :=
    poly_trunc_mono q F N G (succ d1) (d2 + succ d1) pos hG.andE₂.andE₁ (le_add_left (succ d1) d2)
  have hGD1_pad : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N G D1) (d2 + succ (d1 * D1)) ≐
      jetPower q F R S N G D1 :=
    poly_trunc_mono q F N (jetPower q F R S N G D1) (succ (d1 * D1)) (d2 + succ (d1 * D1)) pos
      hGD1_tr (le_add_left (succ (d1 * D1)) d2)
  have hUG_deg : Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ d1)) N :=
    prtc_le_two_d2_d1_one d1 d2 D1 N hD1 hN
  have hU1G_deg : Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ (d1 * D1))) N :=
    prtc_le_two_d2_d1D1_one d1 d2 D1 N hN
  have hUG_mul : Γ ⊢[PRAAx] polyMod q F R S N H d2 (jetMul q F R S N U G) ≐
      polyModMul q F R S N H d2 U G :=
    poly_mod_mul_eq_modMul q F R S N H d2 U G zero (succ d1) hq hF hR hH hU_pad hG_pad hUG_deg
  have hU1G_mul : Γ ⊢[PRAAx] polyMod q F R S N H d2 (jetMul q F R S N U1 (jetPower q F R S N G D1)) ≐
      polyModMul q F R S N H d2 U1 (jetPower q F R S N G D1) :=
    poly_mod_mul_eq_modMul q F R S N H d2 U1 (jetPower q F R S N G D1) zero (succ (d1 * D1))
      hq hF hR hH hU1_pad hGD1_pad hU1G_deg
  have hpowG : Γ ⊢[PRAAx] polyModPow q F R S N H d2 G D1 ≐
      polyMod q F R S N H d2 (jetPower q F R S N G D1) :=
    prtc_poly_modPow_eq_mod_power_of_trunc q F R S N H d2 G d1 D1 hq hF hR hH hd2
      hG.andE₂.andE₁ (prtc_le_two_d2_add_d1D1_two d1 d2 D1 N hd1 hD1 hN)
  have hmod_U1GD1 : Γ ⊢[PRAAx]
      polyMod q F R S N H d2 (jetMul q F R S N U1 (jetPower q F R S N G D1)) ≐ jetUnit q F R S N :=
    hU1G_mul.eqTrans
      ((poly_modMul_mod_right q F R S N H d2 U1 (jetPower q F R S N G D1) hq hF hR hH).eqSymm.eqTrans
        ((poly_modMul_congr q F R S N H d2 (.eqRefl U1) hpowG.eqSymm).eqTrans
          ((poly_modPow_mul q F R S N H d2 U G D1 hq hF hR hH hd2 h2d2).eqSymm.eqTrans
            ((poly_modPow_congr q F R S N H d2 hUG_mul.eqSymm (.eqRefl D1)).eqTrans
              ((poly_modPow_mod_arg q F R S N H d2 (jetMul q F R S N U G) D1 hq hF hR hH).eqTrans
                hpow_1)))))
  let diff := polySub q F N (jetUnit q F R S N) (jetMul q F R S N U1 (jetPower q F R S N G D1))
  have hU1G_red := poly_mul_red q F R S N U1 (jetPower q F R S N G D1) pos
  have hdiff_mod_zero : Γ ⊢[PRAAx] polyMod q F R S N H d2 diff ≐ jetZero q F N :=
    (poly_mod_sub q F R S N H d2 (jetUnit q F R S N)
      (jetMul q F R S N U1 (jetPower q F R S N G D1)) hq hF hR hH hU1G_red).eqTrans
      ((poly_sub_congr q F N (poly_mod_unit q F R S N H d2 hq hF hR hH hd2) hmod_U1GD1).eqTrans
        (poly_add_neg q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR)))
  have sp_diff := poly_mod_spec_raw q F R S N H d2 diff hq hF hR hH
  have hdiff_red : Γ ⊢[PRAAx] jetScale q F N one diff ≐ diff :=
    poly_add_red q F N (jetUnit q F R S N) _ pos (jet_unit_one q F R S N hq hF hR)
      (poly_neg_red q F N _ pos)
  have hdiff_VH : Γ ⊢[PRAAx] diff ≐ jetMul q F R S N V1 H :=
    hdiff_red.eqSymm.eqTrans (sp_diff.andE₂.andE₂.eqTrans
      ((jet_add_congr q F N (.eqRefl (jetMul q F R S N V1 H)) hdiff_mod_zero).eqTrans
        (poly_add_zero q F N (jetMul q F R S N V1 H) pos
          (poly_mul_red q F R S N V1 H pos))))
  have hBez_out : Γ ⊢[PRAAx]
      jetAdd q F N (jetMul q F R S N U1 (jetPower q F R S N G D1)) (jetMul q F R S N V1 H) ≐
        jetUnit q F R S N :=
    (jet_add_congr q F N (.eqRefl _) hdiff_VH.eqSymm).eqTrans
      ((jet_add_comm q F N (jetMul q F R S N U1 (jetPower q F R S N G D1)) diff).eqTrans
        (poly_sub_add_cancel q F N (jetUnit q F R S N)
          (jetMul q F R S N U1 (jetPower q F R S N G D1)) pos
          (jet_unit_one q F R S N hq hF hR) hU1G_red))
  have hdiff_tr : Γ ⊢[PRAAx] polyTrunc q F N diff (d2 + d1 * D1) ≐ diff :=
    poly_trunc_add q F N (jetUnit q F R S N) _ (d2 + d1 * D1) pos
      (poly_trunc_unit q F R S N (d2 + d1 * D1) hq hF hR
        (le_trans hd2 (le_add_right d2 (d1 * D1))))
      (poly_trunc_neg q F N _ (d2 + d1 * D1) pos
        (poly_trunc_mul_succ_right q F R S N U1 (jetPower q F R S N G D1) d2 (d1 * D1) pos
          hU1_tr hGD1_tr))
  have hV1_tr : Γ ⊢[PRAAx] polyTrunc q F N V1 (d1 * D1) ≐ V1 :=
    poly_modQuot_trunc_of_trunc q F R S N H d2 diff (d1 * D1) hq hF hR hH hdiff_tr
      (prtc_le_d2_d1D1 d1 d2 D1 N hN)
  exact .andI hU1_tr (.andI hV1_tr hBez_out)

theorem poly_bezout_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 U V D1 D2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    let U2 := polyBezoutPowU q F R S N G H d1 d2 U D1 D2
    let V2 := polyBezoutPowV q F R S N G H d1 d2 U D1 D2
    Γ ⊢[PRAAx] polyTrunc q F N U2 (d2 * D2) ≐ U2 ⋏
      polyTrunc q F N V2 (d1 * D1) ≐ V2 ⋏
      jetAdd q F N (jetMul q F R S N U2 (jetPower q F R S N G D1))
        (jetMul q F R S N V2 (jetPower q F R S N H D2)) ≐ jetUnit q F R S N := by
  intro U2 V2
  have hL := poly_bezout_pow_left q F R S N G H d1 d2 U V D1 hq hF hR hG hH hd1 hd2 hD1
    (prtc_le_two_mul_split_left d1 d2 D1 D2 N hD2 hN) hU hV hBez
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _)
    (prtc_lt_of_two_mul_add_one (d1 * D1 + d2 * D2) N hN)
  have hGD1_mon := poly_monic_power q F R S N G d1 D1 hq hF hR hN0 hG
    (le_trans (Common.succ_le_succ (le_add_right (d1 * D1) (d2 * D2)))
      (prtc_lt_of_two_mul_add_one (d1 * D1 + d2 * D2) N hN))
  have hR' := poly_bezout_pow_left q F R S N H (jetPower q F R S N G D1) d2 (d1 * D1)
    (polyBezoutPowLeftV q F R S N G H d2 U D1) (polyBezoutPowLeftU q F R S N H d2 U D1) D2
    hq hF hR hH hGD1_mon hd2 (prtc_le_one_mul d1 D1 hd1 hD1) hD2
    (prtc_le_two_mul_split_right d1 d2 D1 D2 N hN) hL.andE₂.andE₁ hL.andE₁
    ((jet_add_comm q F N _ _).eqTrans hL.andE₂.andE₂)
  exact .andI hR'.andE₂.andE₁ (.andI hR'.andE₁
    ((jet_add_comm q F N _ _).eqTrans hR'.andE₂.andE₂))

theorem poly_bezout_pow_left_mod_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G0 H0 d1 d2 U0 V0 z B0 D1 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2) (hD1 : Γ ⊢[PRAAx] le one D1)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let U1 := polyBezoutPowLeftU q F R S N H0 d2 U0 D1
    let V1 := polyBezoutPowLeftV q F R S N G0 H0 d2 U0 D1
    let W1 := polyBezoutPowLeftWit q F R S N H0 d2 z B0 D1
    Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1 ⋏
      polyTrunc q F N V1 (d1 * D1) ≐ V1 ⋏
      polyTrunc q F N W1 d2 ≐ W1 ⋏
      polySub q F N
        (jetAdd q F N (jetMul q F R S N U1 (jetPower q F R S N G0 D1)) (jetMul q F R S N V1 H0))
        (jetUnit q F R S N) ≐ jetAct q F R S N z W1 := by
  intro U1 V1 W1
  have pos := le_trans Common.one_le_two hq
  have h2d2 : Γ ⊢[PRAAx] le (two * d2) N :=
    le_trans (prtc_mul_le_mul_left two d2 (d1 * D1 + d2) (le_add_left d2 (d1 * D1)))
      (prtc_le_two_mul_of_add_one (d1 * D1 + d2) one N hN)
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _)
    (prtc_lt_of_two_mul_add_one (d1 * D1 + d2) N hN)
  have hGD1_mon := poly_monic_power q F R S N G0 d1 D1 hq hF hR hN0 hG0
    (le_trans (Common.succ_le_succ (le_add_right (d1 * D1) d2))
      (prtc_lt_of_two_mul_add_one (d1 * D1 + d2) N hN))
  have hGD1_tr := hGD1_mon.andE₂.andE₁
  have hU1_tr : Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1 :=
    poly_modPow_trunc q F R S N H0 d2 U0 D1 hq hF hR hH0
  have hW1_tr : Γ ⊢[PRAAx] polyTrunc q F N W1 d2 ≐ W1 :=
    poly_unitAddActPowWit_trunc q F R S N H0 d2 z (polyMod q F R S N H0 d2 B0) D1 hq hF hR hH0
  have hUG_mod : Γ ⊢[PRAAx] polyMod q F R S N H0 d2 (jetMul q F R S N U0 G0) ≐
      jetAdd q F N (jetUnit q F R S N) (jetAct q F R S N z (polyMod q F R S N H0 d2 B0)) := by
    have hV0_m : Γ ⊢[PRAAx] polyTrunc q F N V0 (monus N d2) ≐ V0 :=
      poly_trunc_mono q F N V0 d1 (monus N d2) pos hV0 (prtc_le_d_monus d1 D1 d2 N hD1 hN)
    have hVH_zero := poly_mod_mul_left_zero q F R S N H0 d2 V0 hq hF hR hH0 hV0_m
    have hmod_lhs : Γ ⊢[PRAAx]
        polyMod q F R S N H0 d2 (polySub q F N
          (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N)) ≐
        polySub q F N (polyMod q F R S N H0 d2 (jetMul q F R S N U0 G0)) (jetUnit q F R S N) :=
      (poly_mod_sub q F R S N H0 d2 _ (jetUnit q F R S N) hq hF hR hH0
        (jet_unit_one q F R S N hq hF hR)).eqTrans
        (poly_sub_congr q F N
          ((poly_mod_add q F R S N H0 d2 _ _ hq hF hR hH0).eqTrans
            ((jet_add_congr q F N (.eqRefl _) hVH_zero).eqTrans
              (poly_add_zero q F N _ pos (poly_mod_red q F R S N H0 d2 _ hq hF hR hH0))))
          (poly_mod_unit q F R S N H0 d2 hq hF hR hH0 hd2))
    have hsub_eq : Γ ⊢[PRAAx]
        polySub q F N (polyMod q F R S N H0 d2 (jetMul q F R S N U0 G0)) (jetUnit q F R S N) ≐
        jetAct q F R S N z (polyMod q F R S N H0 d2 B0) :=
      hmod_lhs.eqSymm.eqTrans ((poly_mod_congr q F R S N H0 d2 hEB0).eqTrans
        (poly_mod_act q F R S N H0 d2 z B0 hq hF hR hH0))
    have hUG_red := poly_mod_red q F R S N H0 d2 (jetMul q F R S N U0 G0) hq hF hR hH0
    exact (poly_sub_add_cancel q F N (polyMod q F R S N H0 d2 (jetMul q F R S N U0 G0))
      (jetUnit q F R S N) pos hUG_red (jet_unit_one q F R S N hq hF hR)).eqSymm.eqTrans
      (jet_add_congr q F N hsub_eq (.eqRefl _) |>.eqTrans (jet_add_comm q F N _ _))
  have hpow_rhs : Γ ⊢[PRAAx] polyModPow q F R S N H0 d2 (jetMul q F R S N U0 G0) D1 ≐
      jetAdd q F N (jetUnit q F R S N) (jetAct q F R S N z W1) :=
    (poly_modPow_mod_arg q F R S N H0 d2 (jetMul q F R S N U0 G0) D1 hq hF hR hH0).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N H0 d2 hUG_mod (.eqRefl D1)).eqTrans
        (poly_modPow_unit_add_act q F R S N H0 d2 z (polyMod q F R S N H0 d2 B0) D1 hq hF hR hH0 hd2))
  have hU0_pad : Γ ⊢[PRAAx] polyTrunc q F N U0 (d2 + zero) ≐ U0 :=
    (poly_trunc_congr q F N (.eqRefl U0) (by ipra_ring : Γ ⊢[PRAAx] d2 + zero ≐ d2)).eqTrans hU0
  have hU1_pad : Γ ⊢[PRAAx] polyTrunc q F N U1 (d2 + zero) ≐ U1 :=
    (poly_trunc_congr q F N (.eqRefl U1) (by ipra_ring : Γ ⊢[PRAAx] d2 + zero ≐ d2)).eqTrans hU1_tr
  have hG0_pad : Γ ⊢[PRAAx] polyTrunc q F N G0 (d2 + succ d1) ≐ G0 :=
    poly_trunc_mono q F N G0 (succ d1) (d2 + succ d1) pos hG0.andE₂.andE₁ (le_add_left (succ d1) d2)
  have hGD1_pad : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N G0 D1) (d2 + succ (d1 * D1)) ≐
      jetPower q F R S N G0 D1 :=
    poly_trunc_mono q F N (jetPower q F R S N G0 D1) (succ (d1 * D1)) (d2 + succ (d1 * D1)) pos
      hGD1_tr (le_add_left (succ (d1 * D1)) d2)
  have hUG_deg : Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ d1)) N :=
    prtc_le_two_d2_d1_one d1 d2 D1 N hD1 hN
  have hU1G_deg : Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + succ (d1 * D1))) N :=
    prtc_le_two_d2_d1D1_one d1 d2 D1 N hN
  have hUG_mul := poly_mod_mul_eq_modMul q F R S N H0 d2 U0 G0 zero (succ d1) hq hF hR hH0
    hU0_pad hG0_pad hUG_deg
  have hU1G_mul := poly_mod_mul_eq_modMul q F R S N H0 d2 U1 (jetPower q F R S N G0 D1) zero
    (succ (d1 * D1)) hq hF hR hH0 hU1_pad hGD1_pad hU1G_deg
  have hpowG : Γ ⊢[PRAAx] polyModPow q F R S N H0 d2 G0 D1 ≐
      polyMod q F R S N H0 d2 (jetPower q F R S N G0 D1) :=
    prtc_poly_modPow_eq_mod_power_of_trunc q F R S N H0 d2 G0 d1 D1 hq hF hR hH0 hd2
      hG0.andE₂.andE₁ (prtc_le_two_d2_add_d1D1_two d1 d2 D1 N hd1 hD1 hN)
  have hmod_U1GD1 : Γ ⊢[PRAAx]
      polyMod q F R S N H0 d2 (jetMul q F R S N U1 (jetPower q F R S N G0 D1)) ≐
      jetAdd q F N (jetUnit q F R S N) (jetAct q F R S N z W1) :=
    hU1G_mul.eqTrans
      ((poly_modMul_mod_right q F R S N H0 d2 U1 (jetPower q F R S N G0 D1) hq hF hR hH0).eqSymm.eqTrans
        ((poly_modMul_congr q F R S N H0 d2 (.eqRefl U1) hpowG.eqSymm).eqTrans
          ((poly_modPow_mul q F R S N H0 d2 U0 G0 D1 hq hF hR hH0 hd2 h2d2).eqSymm.eqTrans
            ((poly_modPow_congr q F R S N H0 d2 hUG_mul.eqSymm (.eqRefl D1)).eqTrans
              ((poly_modPow_mod_arg q F R S N H0 d2 (jetMul q F R S N U0 G0) D1 hq hF hR hH0).eqTrans
                hpow_rhs)))))
  let prodA := jetMul q F R S N U1 (jetPower q F R S N G0 D1)
  let diff := polySub q F N (jetUnit q F R S N) prodA
  have hU1G_red := poly_mul_red q F R S N U1 (jetPower q F R S N G0 D1) pos
  have hdiff_mod : Γ ⊢[PRAAx] polyMod q F R S N H0 d2 diff ≐ polyNeg q F N (jetAct q F R S N z W1) := by
    have h1sub : Γ ⊢[PRAAx]
        polySub q F N (jetUnit q F R S N) (jetAdd q F N (jetUnit q F R S N) (jetAct q F R S N z W1)) ≐
        polyNeg q F N (jetAct q F R S N z W1) :=
      (jet_add_congr q F N (.eqRefl (jetUnit q F R S N))
        (poly_neg_add q F N (jetUnit q F R S N) (jetAct q F R S N z W1) pos)).eqTrans
        ((jet_add_assoc q F N (jetUnit q F R S N) (polyNeg q F N (jetUnit q F R S N))
          (polyNeg q F N (jetAct q F R S N z W1)) pos).eqSymm.eqTrans
          ((jet_add_congr q F N
            (poly_add_neg q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR))
            (.eqRefl _)).eqTrans
            (poly_zero_add q F N _ pos (poly_neg_red q F N (jetAct q F R S N z W1) pos))))
    exact (poly_mod_sub q F R S N H0 d2 (jetUnit q F R S N) prodA hq hF hR hH0 hU1G_red).eqTrans
      ((poly_sub_congr q F N (poly_mod_unit q F R S N H0 d2 hq hF hR hH0 hd2) hmod_U1GD1).eqTrans h1sub)
  have sp_diff := poly_mod_spec_raw q F R S N H0 d2 diff hq hF hR hH0
  have hdiff_red : Γ ⊢[PRAAx] jetScale q F N one diff ≐ diff :=
    poly_add_red q F N (jetUnit q F R S N) _ pos (jet_unit_one q F R S N hq hF hR)
      (poly_neg_red q F N prodA pos)
  have hdiff_rhs : Γ ⊢[PRAAx] diff ≐
      jetAdd q F N (jetMul q F R S N V1 H0) (polyNeg q F N (jetAct q F R S N z W1)) :=
    hdiff_red.eqSymm.eqTrans (sp_diff.andE₂.andE₂.eqTrans
      (jet_add_congr q F N (.eqRefl (jetMul q F R S N V1 H0)) hdiff_mod))
  have hBez_wit : Γ ⊢[PRAAx]
      polySub q F N (jetAdd q F N prodA (jetMul q F R S N V1 H0)) (jetUnit q F R S N) ≐
        jetAct q F R S N z W1 :=
    prtc_sub_eq_of_sub_eq_add_neg q F R S N prodA (jetMul q F R S N V1 H0) (jetAct q F R S N z W1)
      hq hF hR hU1G_red (poly_mul_red q F R S N V1 H0 pos) (poly_act_red q F R S N z W1 pos) hdiff_rhs
  have hzW1_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z W1) (d2 + d1 * D1) ≐
      jetAct q F R S N z W1 :=
    poly_trunc_mono q F N (jetAct q F R S N z W1) d2 (d2 + d1 * D1) pos
      ((prtc_trunc_act_comm q F R S N z W1 d2 hq hF).eqTrans
        (jet_act_congr q F R S N (.eqRefl z) hW1_tr))
      (le_add_right d2 (d1 * D1))
  have hdiff_tr : Γ ⊢[PRAAx] polyTrunc q F N diff (d2 + d1 * D1) ≐ diff :=
    poly_trunc_add q F N (jetUnit q F R S N) _ (d2 + d1 * D1) pos
      (poly_trunc_unit q F R S N (d2 + d1 * D1) hq hF hR
        (le_trans hd2 (le_add_right d2 (d1 * D1))))
      (poly_trunc_neg q F N _ (d2 + d1 * D1) pos
        (poly_trunc_mul_succ_right q F R S N U1 (jetPower q F R S N G0 D1) d2 (d1 * D1) pos
          hU1_tr hGD1_tr))
  have hV1_tr : Γ ⊢[PRAAx] polyTrunc q F N V1 (d1 * D1) ≐ V1 :=
    poly_modQuot_trunc_of_trunc q F R S N H0 d2 diff (d1 * D1) hq hF hR hH0 hdiff_tr
      (prtc_le_d2_d1D1 d1 d2 D1 N hN)
  exact .andI hU1_tr (.andI hV1_tr (.andI hW1_tr hBez_wit))

theorem poly_bezout_pow_mod_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G0 H0 d1 d2 U0 V0 z B0 D1 D2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
    let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
    let W2 := polyBezoutPowWit q F R S N G0 H0 d1 d2 z B0 D1 D2
    Γ ⊢[PRAAx] polyTrunc q F N U2 (d2 * D2) ≐ U2 ⋏
      polyTrunc q F N V2 (d1 * D1) ≐ V2 ⋏
      polyTrunc q F N W2 (d1 * D1) ≐ W2 ⋏
      polySub q F N
        (jetAdd q F N (jetMul q F R S N U2 (jetPower q F R S N G0 D1))
          (jetMul q F R S N V2 (jetPower q F R S N H0 D2)))
        (jetUnit q F R S N) ≐ jetAct q F R S N z W2 := by
  intro U2 V2 W2
  have hL := poly_bezout_pow_left_mod_act q F R S N G0 H0 d1 d2 U0 V0 z B0 D1 hq hF hR hG0 hH0
    hd1 hd2 hD1 (prtc_le_two_mul_split_left d1 d2 D1 D2 N hD2 hN) hU0 hV0 hEB0
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _)
    (prtc_lt_of_two_mul_add_one (d1 * D1 + d2 * D2) N hN)
  have hGD1_mon := poly_monic_power q F R S N G0 d1 D1 hq hF hR hN0 hG0
    (le_trans (Common.succ_le_succ (le_add_right (d1 * D1) (d2 * D2)))
      (prtc_lt_of_two_mul_add_one (d1 * D1 + d2 * D2) N hN))
  have hR' := poly_bezout_pow_left_mod_act q F R S N H0 (jetPower q F R S N G0 D1) d2 (d1 * D1)
    (polyBezoutPowLeftV q F R S N G0 H0 d2 U0 D1) (polyBezoutPowLeftU q F R S N H0 d2 U0 D1) z
    (polyBezoutPowLeftWit q F R S N H0 d2 z B0 D1) D2
    hq hF hR hH0 hGD1_mon hd2 (prtc_le_one_mul d1 D1 hd1 hD1) hD2
    (prtc_le_two_mul_split_right d1 d2 D1 D2 N hN) hL.andE₂.andE₁ hL.andE₁
    ((poly_sub_congr q F N (jet_add_comm q F N _ _) (.eqRefl (jetUnit q F R S N))).eqTrans
      hL.andE₂.andE₂.andE₂)
  exact .andI hR'.andE₂.andE₁ (.andI hR'.andE₁ (.andI hR'.andE₂.andE₂.andE₁
    ((poly_sub_congr q F N (jet_add_comm q F N _ _) (.eqRefl (jetUnit q F R S N))).eqTrans
      hR'.andE₂.andE₂.andE₂)))

theorem jet_map_polyBezoutPowLeftU [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N H d2 U D1 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2) :
    Γ ⊢[PRAAx] jetMap φ N x (polyBezoutPowLeftU q F R S N H d2 U D1) ≐
      polyBezoutPowLeftU q' F' R' S' N (jetMap φ N x H) d2 (jetMap φ N x U) D1 :=
  jet_map_polyModPow φ q F R S q' F' R' S' x N H d2 U D1 hq hF hR hq' hF' hR' hφ hH

theorem jet_map_polyBezoutPowLeftV [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G H d2 U D1 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2) :
    Γ ⊢[PRAAx] jetMap φ N x (polyBezoutPowLeftV q F R S N G H d2 U D1) ≐
      polyBezoutPowLeftV q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H) d2
        (jetMap φ N x U) D1 := by
  refine (jet_map_polyModQuot φ q F R S q' F' R' S' x N H d2 _ hq hF hR hq' hF' hR' hφ hH).eqTrans ?_
  refine poly_modQuot_congr q' F' R' S' N (jetMap φ N x H) d2 ?_
  refine (jet_map_polySub φ q F R S q' F' R' S' x N _ _ hq hF hR hq' hF' hR' hφ).eqTrans ?_
  refine poly_sub_congr q' F' N (jet_map_unit φ q F R S q' F' R' S' x N hφ) ?_
  refine (jet_map_mul φ q F R S q' F' R' S' x N _ _ hφ).eqTrans ?_
  exact jet_mul_congr q' F' R' S' N
    (jet_map_polyBezoutPowLeftU φ q F R S q' F' R' S' x N H d2 U D1 hq hF hR hq' hF' hR' hφ hH)
    (jet_map_power φ q F R S q' F' R' S' x N G D1 hφ)

private theorem prtc_bezoutPowLeftU_congr (q F R S N d2 D1 : PTm n) {H H' U U' : PTm n}
    (hH : Γ ⊢[PRAAx] H ≐ H') (hU : Γ ⊢[PRAAx] U ≐ U') :
    Γ ⊢[PRAAx] polyBezoutPowLeftU q F R S N H d2 U D1 ≐
      polyBezoutPowLeftU q F R S N H' d2 U' D1 := by
  ipra_congr (polyBezoutPowLeftU (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hH, .eqRefl d2, hU, .eqRefl D1]

private theorem prtc_bezoutPowLeftV_congr (q F R S N d2 D1 : PTm n) {G G' H H' U U' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hH : Γ ⊢[PRAAx] H ≐ H') (hU : Γ ⊢[PRAAx] U ≐ U') :
    Γ ⊢[PRAAx] polyBezoutPowLeftV q F R S N G H d2 U D1 ≐
      polyBezoutPowLeftV q F R S N G' H' d2 U' D1 := by
  ipra_congr (polyBezoutPowLeftV (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) : PTm 10)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, hH, .eqRefl d2, hU, .eqRefl D1]

theorem jet_map_polyBezoutPowU [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G H d1 d2 U D1 D2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hN0 : Γ ⊢[PRAAx] lt zero N) (hdeg : Γ ⊢[PRAAx] lt (d1 * D1) N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyBezoutPowU q F R S N G H d1 d2 U D1 D2) ≐
      polyBezoutPowU q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H) d1 d2
        (jetMap φ N x U) D1 D2 := by
  have hGD1 := poly_monic_power q F R S N G d1 D1 hq hF hR hN0 hG hdeg
  have hStep := jet_map_polyBezoutPowLeftV φ q F R S q' F' R' S' x N H (jetPower q F R S N G D1)
    (d1 * D1) (polyBezoutPowLeftV q F R S N G H d2 U D1) D2 hq hF hR hq' hF' hR' hφ hGD1
  have hG' : Γ ⊢[PRAAx] jetMap φ N x (jetPower q F R S N G D1) ≐
      jetPower q' F' R' S' N (jetMap φ N x G) D1 :=
    jet_map_power φ q F R S q' F' R' S' x N G D1 hφ
  have hV' := jet_map_polyBezoutPowLeftV φ q F R S q' F' R' S' x N G H d2 U D1
    hq hF hR hq' hF' hR' hφ hH
  exact hStep.eqTrans (prtc_bezoutPowLeftV_congr q' F' R' S' N (d1 * D1) D2
    (.eqRefl (jetMap φ N x H)) hG' hV')

theorem jet_map_polyBezoutPowV [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G H d1 d2 U D1 D2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hN0 : Γ ⊢[PRAAx] lt zero N) (hdeg : Γ ⊢[PRAAx] lt (d1 * D1) N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyBezoutPowV q F R S N G H d1 d2 U D1 D2) ≐
      polyBezoutPowV q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H) d1 d2
        (jetMap φ N x U) D1 D2 := by
  have hGD1 := poly_monic_power q F R S N G d1 D1 hq hF hR hN0 hG hdeg
  have hStep := jet_map_polyBezoutPowLeftU φ q F R S q' F' R' S' x N (jetPower q F R S N G D1)
    (d1 * D1) (polyBezoutPowLeftV q F R S N G H d2 U D1) D2 hq hF hR hq' hF' hR' hφ hGD1
  have hG' : Γ ⊢[PRAAx] jetMap φ N x (jetPower q F R S N G D1) ≐
      jetPower q' F' R' S' N (jetMap φ N x G) D1 :=
    jet_map_power φ q F R S q' F' R' S' x N G D1 hφ
  have hV' := jet_map_polyBezoutPowLeftV φ q F R S q' F' R' S' x N G H d2 U D1
    hq hF hR hq' hF' hR' hφ hH
  exact hStep.eqTrans (prtc_bezoutPowLeftU_congr q' F' R' S' N (d1 * D1) D2 hG' hV')

/-! ## Section 2: CRT Compatibility with Composition, Nilpotence, Units, Newton Roots, and Evaluation -/

omit [Coefficients] in
private theorem prtc_lt_double_of_one (d N : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] d + d ≐ two * d)
    (add_le_add_left d hd)) h2d

theorem poly_crt_compMod [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 Fpoly A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyCompMod q F R S N G d1 Fpoly A m) (polyCompMod q F R S N H d2 Fpoly B m) ≐
      polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly
        (polyCrt q F R S N G H U V d1 d2 A B) m := by
  let P_GH := jetMul q F R S N G H
  let C := polyCrt q F R S N G H U V d1 d2 A B
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  ipra_induct m using [subst_polyCrt, subst_polyCompMod, subst_jetMul, PTm.subst_add]
  · refine (poly_crt_congr q F R S N G H U V d1 d2
      (poly_compMod_zero q F R S N G d1 Fpoly A)
      (poly_compMod_zero q F R S N H d2 Fpoly B)).eqTrans ?_
    exact (poly_crt_zero q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
      (poly_compMod_zero q F R S N P_GH (d1 + d2) Fpoly C).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hH, hd1, hd2, h2d, hU, hV, hBez]
      using [subst_polyCrt, subst_polyCompMod, subst_jetMul, PTm.subst_add]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, H, U, V, d1, d2, Fpoly, A, B]
    have pos := le_trans Common.one_le_two hq
    let P_GH' := jetMul q' F' R' S' N' G' H'
    let C' := polyCrt q' F' R' S' N' G' H' U' V' d1' d2' A' B'
    have hdP' : _ ⊢[PRAAx] lt (d1' + d2') N' :=
      prtc_lt_double_of_one (d1' + d2') N' (le_trans hd1 (le_add_right d1' d2')) h2d
    have hP' := poly_monic_mul q' F' R' S' N' G' H' d1' d2' hq hF hR hG hH hdP'
    have hsucc : _ ⊢[PRAAx] polyCrt q' F' R' S' N' G' H' U' V' d1' d2'
        (polyCompMod q' F' R' S' N' G' d1' Fpoly' A' (succ m'))
        (polyCompMod q' F' R' S' N' H' d2' Fpoly' B' (succ m')) ≐
        jetAdd q' F' N' (polyCompMod q' F' R' S' N' P_GH' (d1' + d2') Fpoly' C' m')
          (jetAct q' F' R' S' N' (entry Fpoly' m') (polyModPow q' F' R' S' N' P_GH' (d1' + d2') C' m')) :=
      (poly_crt_congr q' F' R' S' N' G' H' U' V' d1' d2'
        (poly_compMod_succ q' F' R' S' N' G' d1' Fpoly' A' m')
        (poly_compMod_succ q' F' R' S' N' H' d2' Fpoly' B' m')).eqTrans
        ((poly_crt_mod_args q' F' R' S' N' G' H' U' V' d1' d2' _ _ hq hF hR hG hH).eqTrans
          ((poly_crt_add q' F' R' S' N' G' H' U' V' d1' d2' _ _ _ _
            hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
            (jet_add_congr q' F' N' ih
              ((poly_crt_act q' F' R' S' N' G' H' U' V' d1' d2' (entry Fpoly' m') _ _
                hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
                (jet_act_congr q' F' R' S' N' (.eqRefl (entry Fpoly' m'))
                  (poly_crt_pow q' F' R' S' N' G' H' U' V' d1' d2' A' B' m'
                    hq hF hR hG hH hd1 hd2 h2d hU hV hBez))))))
    have htr_act : _ ⊢[PRAAx] polyTrunc q' F' N'
        (jetAct q' F' R' S' N' (entry Fpoly' m') (polyModPow q' F' R' S' N' P_GH' (d1' + d2') C' m'))
        (d1' + d2') ≐
        jetAct q' F' R' S' N' (entry Fpoly' m') (polyModPow q' F' R' S' N' P_GH' (d1' + d2') C' m') :=
      (prtc_trunc_act_comm q' F' R' S' N' (entry Fpoly' m') _ (d1' + d2') hq hF).eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl _)
          (poly_modPow_trunc q' F' R' S' N' P_GH' (d1' + d2') C' m' hq hF hR hP'))
    have htr_sum := poly_trunc_add q' F' N' _ _ (d1' + d2') pos
      (poly_compMod_trunc q' F' R' S' N' P_GH' (d1' + d2') Fpoly' C' m' hq hF hR hP') htr_act
    exact hsucc.eqTrans
      ((poly_mod_eq_self_of_trunc q' F' R' S' N' P_GH' (d1' + d2') _ hq hF hR hP' htr_sum).eqSymm.eqTrans
        (poly_compMod_succ q' F' R' S' N' P_GH' (d1' + d2') Fpoly' C' m').eqSymm)

theorem poly_crt_compMod_zero_of_components [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 Fpoly A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hA : Γ ⊢[PRAAx] polyCompMod q F R S N G d1 Fpoly A m ≐ jetZero q F N)
    (hB : Γ ⊢[PRAAx] polyCompMod q F R S N H d2 Fpoly B m ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly
        (polyCrt q F R S N G H U V d1 d2 A B) m ≐ jetZero q F N :=
  (poly_crt_compMod q F R S N G H U V d1 d2 Fpoly A B m hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm.eqTrans
    ((poly_crt_congr q F R S N G H U V d1 d2 hA hB).eqTrans
      (poly_crt_zero q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez))

theorem poly_crt_compMod_proj_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 Fpoly X m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hX : Γ ⊢[PRAAx] polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly X m ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d1 Fpoly X m ≐ jetZero q F N := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_compMod_of_mul_factor q F R S N (jetMul q F R S N G H) G H (d1 + d2) d1 d2
      Fpoly X m hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N G d1 hX).eqTrans (poly_mod_zero q F R S N G d1 hq hF hR hG))

theorem poly_crt_compMod_proj_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 Fpoly X m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hX : Γ ⊢[PRAAx] polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly X m ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N H d2 Fpoly X m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] jetMul q F R S N G H ≐ jetMul q F R S N H G :=
    jet_mul_comm q F R S N G H pos hF
  exact (poly_compMod_of_mul_factor q F R S N (jetMul q F R S N G H) H G (d1 + d2) d2 d1
      Fpoly X m hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N H d2 hX).eqTrans (poly_mod_zero q F R S N H d2 hq hF hR hH))

theorem poly_crt_nilpotent_of_components [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B m1 m2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hA : Γ ⊢[PRAAx] polyModPow q F R S N G d1 A m1 ≐ jetZero q F N)
    (hB : Γ ⊢[PRAAx] polyModPow q F R S N H d2 B m2 ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModPow q F R S N (jetMul q F R S N G H) (d1 + d2)
        (polyCrt q F R S N G H U V d1 d2 A B) (m1 + m2) ≐ jetZero q F N := by
  have h2d1 : Γ ⊢[PRAAx] le (two * d1) N :=
    le_trans (prtc_mul_le_mul_left two d1 (d1 + d2) (le_add_right d1 d2)) h2d
  have h2d2 : Γ ⊢[PRAAx] le (two * d2) N :=
    le_trans (prtc_mul_le_mul_left two d2 (d1 + d2) (le_add_left d2 d1)) h2d
  have hA_sum : Γ ⊢[PRAAx] polyModPow q F R S N G d1 A (m1 + m2) ≐ jetZero q F N :=
    (poly_modPow_add q F R S N G d1 A m1 m2 hq hF hR hG hd1 h2d1).eqTrans
      ((poly_modMul_congr q F R S N G d1 hA (.eqRefl _)).eqTrans
        (poly_modMul_zero_left q F R S N G d1 _ hq hF hR hG))
  have hB_sum : Γ ⊢[PRAAx] polyModPow q F R S N H d2 B (m1 + m2) ≐ jetZero q F N :=
    (poly_modPow_congr q F R S N H d2 (.eqRefl B) (by ipra_ring : Γ ⊢[PRAAx] m1 + m2 ≐ m2 + m1)).eqTrans
      ((poly_modPow_add q F R S N H d2 B m2 m1 hq hF hR hH hd2 h2d2).eqTrans
        ((poly_modMul_congr q F R S N H d2 hB (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N H d2 _ hq hF hR hH)))
  exact (poly_crt_pow q F R S N G H U V d1 d2 A B (m1 + m2)
      hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm.eqTrans
    ((poly_crt_congr q F R S N G H U V d1 d2 hA_sum hB_sum).eqTrans
      (poly_crt_zero q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez))

theorem poly_crt_nilpotent_proj_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 X m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hX : Γ ⊢[PRAAx] polyModPow q F R S N (jetMul q F R S N G H) (d1 + d2) X m ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d1 X m ≐ jetZero q F N := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_modPow_of_mul_factor q F R S N (jetMul q F R S N G H) G H (d1 + d2) d1 d2
      X m hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N G d1 hX).eqTrans (poly_mod_zero q F R S N G d1 hq hF hR hG))

theorem poly_crt_nilpotent_proj_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 X m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hX : Γ ⊢[PRAAx] polyModPow q F R S N (jetMul q F R S N G H) (d1 + d2) X m ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModPow q F R S N H d2 X m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] jetMul q F R S N G H ≐ jetMul q F R S N H G :=
    jet_mul_comm q F R S N G H pos hF
  exact (poly_modPow_of_mul_factor q F R S N (jetMul q F R S N G H) H G (d1 + d2) d2 d1
      X m hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N H d2 hX).eqTrans (poly_mod_zero q F R S N H d2 hq hF hR hH))

theorem poly_crt_unit_proj_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 X X' : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N (jetMul q F R S N G H) (d1 + d2) X X' ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d1 X X' ≐ jetUnit q F R S N := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_modMul_of_mul_factor q F R S N (jetMul q F R S N G H) G H (d1 + d2) d1 d2
      X X' hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N G d1 hinv).eqTrans (poly_mod_unit q F R S N G d1 hq hF hR hG hd1))

theorem poly_crt_unit_proj_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 X X' : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N (jetMul q F R S N G H) (d1 + d2) X X' ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModMul q F R S N H d2 X X' ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] jetMul q F R S N G H ≐ jetMul q F R S N H G :=
    jet_mul_comm q F R S N G H pos hF
  exact (poly_modMul_of_mul_factor q F R S N (jetMul q F R S N G H) H G (d1 + d2) d2 d1
      X X' hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqSymm.eqTrans
    ((poly_mod_congr q F R S N H d2 hinv).eqTrans (poly_mod_unit q F R S N H d2 hq hF hR hH hd2))

theorem poly_crt_newtonRoot [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 Fpoly m w1 u1 w2 u2 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hw1 : Γ ⊢[PRAAx] polyTrunc q F N w1 d1 ≐ w1)
    (hu1 : Γ ⊢[PRAAx] polyTrunc q F N u1 d1 ≐ u1)
    (hw2 : Γ ⊢[PRAAx] polyTrunc q F N w2 d2 ≐ w2)
    (hu2 : Γ ⊢[PRAAx] polyTrunc q F N u2 d2 ≐ u2) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyNewtonRoot q F R S N G d1 Fpoly m w1 u1 s)
        (polyNewtonRoot q F R S N H d2 Fpoly m w2 u2 s) ≐
      polyNewtonRoot q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly m
        (polyCrt q F R S N G H U V d1 d2 w1 w2)
        (polyCrt q F R S N G H U V d1 d2 u1 u2) s := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  let P_GH := jetMul q F R S N G H
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let Cw := polyCrt q F R S N G H U V d1 d2 w1 w2
  let Cu := polyCrt q F R S N G H U V d1 d2 u1 u2
  let L := polyCrt q F R S N G H U V d1 d2
    (polyNewtonRoot q F R S N G d1 Fpoly m w1 u1 s)
    (polyNewtonRoot q F R S N H d2 Fpoly m w2 u2 s)
  let Rm := polyNewtonRoot q F R S N P_GH (d1 + d2) Fpoly m Cw Cu s
  have hCw_tr := poly_crt_trunc q F R S N G H U V d1 d2 w1 w2 hq hF hR hG hH hdP
  have hL_tr := poly_crt_trunc q F R S N G H U V d1 d2
    (polyNewtonRoot q F R S N G d1 Fpoly m w1 u1 s)
    (polyNewtonRoot q F R S N H d2 Fpoly m w2 u2 s) hq hF hR hG hH hdP
  have hRm_tr := poly_newtonRoot_trunc q F R S N P_GH (d1 + d2) Fpoly m Cw Cu s hq hF hR hP hCw_tr
  have hmG_L : Γ ⊢[PRAAx] polyMod q F R S N G d1 L ≐
      polyNewtonRoot q F R S N G d1 Fpoly m w1 u1 s :=
    (poly_crt_mod_G q F R S N G H U V d1 d2 _ _ hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d1 _ hq hF hR hG
        (poly_newtonRoot_trunc q F R S N G d1 Fpoly m w1 u1 s hq hF hR hG hw1))
  have hmG_R : Γ ⊢[PRAAx] polyMod q F R S N G d1 Rm ≐
      polyNewtonRoot q F R S N G d1 Fpoly m w1 u1 s :=
    (poly_newtonRoot_of_mul_factor q F R S N P_GH G H (d1 + d2) d1 d2 Fpoly m Cw Cu s
      hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqTrans
      (poly_newtonRoot_congr q F R S N G d1 Fpoly m
        ((poly_crt_mod_G q F R S N G H U V d1 d2 w1 w2 hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d1 w1 hq hF hR hG hw1))
        ((poly_crt_mod_G q F R S N G H U V d1 d2 u1 u2 hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d1 u1 hq hF hR hG hu1))
        (.eqRefl s))
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] P_GH ≐ jetMul q F R S N H G := jet_mul_comm q F R S N G H pos hF
  have hmH_L : Γ ⊢[PRAAx] polyMod q F R S N H d2 L ≐
      polyNewtonRoot q F R S N H d2 Fpoly m w2 u2 s :=
    (poly_crt_mod_H q F R S N G H U V d1 d2 _ _ hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N H d2 _ hq hF hR hH
        (poly_newtonRoot_trunc q F R S N H d2 Fpoly m w2 u2 s hq hF hR hH hw2))
  have hmH_R : Γ ⊢[PRAAx] polyMod q F R S N H d2 Rm ≐
      polyNewtonRoot q F R S N H d2 Fpoly m w2 u2 s :=
    (poly_newtonRoot_of_mul_factor q F R S N P_GH H G (d1 + d2) d2 d1 Fpoly m Cw Cu s
      hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqTrans
      (poly_newtonRoot_congr q F R S N H d2 Fpoly m
        ((poly_crt_mod_H q F R S N G H U V d1 d2 w1 w2 hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N H d2 w2 hq hF hR hH hw2))
        ((poly_crt_mod_H q F R S N G H U V d1 d2 u1 u2 hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N H d2 u2 hq hF hR hH hu2))
        (.eqRefl s))
  have hUniq := poly_crt_unique q F R S N G H U V d1 d2 L Rm hq hF hR hG hH h2d hU hV hBez
    (hmG_L.eqTrans hmG_R.eqSymm) (hmH_L.eqTrans hmH_R.eqSymm)
  exact (poly_mod_eq_self_of_trunc q F R S N P_GH (d1 + d2) L hq hF hR hP hL_tr).eqSymm.eqTrans
    (hUniq.eqTrans (poly_mod_eq_self_of_trunc q F R S N P_GH (d1 + d2) Rm hq hF hR hP hRm_tr))

theorem poly_crt_newtonInv [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 Fpoly m w1 u1 w2 u2 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hw1 : Γ ⊢[PRAAx] polyTrunc q F N w1 d1 ≐ w1)
    (hu1 : Γ ⊢[PRAAx] polyTrunc q F N u1 d1 ≐ u1)
    (hw2 : Γ ⊢[PRAAx] polyTrunc q F N w2 d2 ≐ w2)
    (hu2 : Γ ⊢[PRAAx] polyTrunc q F N u2 d2 ≐ u2) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyNewtonInv q F R S N G d1 Fpoly m w1 u1 s)
        (polyNewtonInv q F R S N H d2 Fpoly m w2 u2 s) ≐
      polyNewtonInv q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly m
        (polyCrt q F R S N G H U V d1 d2 w1 w2)
        (polyCrt q F R S N G H U V d1 d2 u1 u2) s := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  let P_GH := jetMul q F R S N G H
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let Cw := polyCrt q F R S N G H U V d1 d2 w1 w2
  let Cu := polyCrt q F R S N G H U V d1 d2 u1 u2
  let L := polyCrt q F R S N G H U V d1 d2
    (polyNewtonInv q F R S N G d1 Fpoly m w1 u1 s)
    (polyNewtonInv q F R S N H d2 Fpoly m w2 u2 s)
  let Rm := polyNewtonInv q F R S N P_GH (d1 + d2) Fpoly m Cw Cu s
  have hCu_tr := poly_crt_trunc q F R S N G H U V d1 d2 u1 u2 hq hF hR hG hH hdP
  have hL_tr := poly_crt_trunc q F R S N G H U V d1 d2
    (polyNewtonInv q F R S N G d1 Fpoly m w1 u1 s)
    (polyNewtonInv q F R S N H d2 Fpoly m w2 u2 s) hq hF hR hG hH hdP
  have hRm_tr := poly_newtonInv_trunc q F R S N P_GH (d1 + d2) Fpoly m Cw Cu s hq hF hR hP hCu_tr
  have hmG_L : Γ ⊢[PRAAx] polyMod q F R S N G d1 L ≐
      polyNewtonInv q F R S N G d1 Fpoly m w1 u1 s :=
    (poly_crt_mod_G q F R S N G H U V d1 d2 _ _ hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d1 _ hq hF hR hG
        (poly_newtonInv_trunc q F R S N G d1 Fpoly m w1 u1 s hq hF hR hG hu1))
  have hmG_R : Γ ⊢[PRAAx] polyMod q F R S N G d1 Rm ≐
      polyNewtonInv q F R S N G d1 Fpoly m w1 u1 s :=
    (poly_newtonInv_of_mul_factor q F R S N P_GH G H (d1 + d2) d1 d2 Fpoly m Cw Cu s
      hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqTrans
      (poly_newtonInv_congr q F R S N G d1 Fpoly m
        ((poly_crt_mod_G q F R S N G H U V d1 d2 w1 w2 hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d1 w1 hq hF hR hG hw1))
        ((poly_crt_mod_G q F R S N G H U V d1 d2 u1 u2 hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d1 u1 hq hF hR hG hu1))
        (.eqRefl s))
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] P_GH ≐ jetMul q F R S N H G := jet_mul_comm q F R S N G H pos hF
  have hmH_L : Γ ⊢[PRAAx] polyMod q F R S N H d2 L ≐
      polyNewtonInv q F R S N H d2 Fpoly m w2 u2 s :=
    (poly_crt_mod_H q F R S N G H U V d1 d2 _ _ hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N H d2 _ hq hF hR hH
        (poly_newtonInv_trunc q F R S N H d2 Fpoly m w2 u2 s hq hF hR hH hu2))
  have hmH_R : Γ ⊢[PRAAx] polyMod q F R S N H d2 Rm ≐
      polyNewtonInv q F R S N H d2 Fpoly m w2 u2 s :=
    (poly_newtonInv_of_mul_factor q F R S N P_GH H G (d1 + d2) d2 d1 Fpoly m Cw Cu s
      hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqTrans
      (poly_newtonInv_congr q F R S N H d2 Fpoly m
        ((poly_crt_mod_H q F R S N G H U V d1 d2 w1 w2 hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N H d2 w2 hq hF hR hH hw2))
        ((poly_crt_mod_H q F R S N G H U V d1 d2 u1 u2 hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N H d2 u2 hq hF hR hH hu2))
        (.eqRefl s))
  have hUniq := poly_crt_unique q F R S N G H U V d1 d2 L Rm hq hF hR hG hH h2d hU hV hBez
    (hmG_L.eqTrans hmG_R.eqSymm) (hmH_L.eqTrans hmH_R.eqSymm)
  exact (poly_mod_eq_self_of_trunc q F R S N P_GH (d1 + d2) L hq hF hR hP hL_tr).eqSymm.eqTrans
    (hUniq.eqTrans (poly_mod_eq_self_of_trunc q F R S N P_GH (d1 + d2) Rm hq hF hR hP hRm_tr))

theorem poly_crt_eval_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyCrt q F R S N G H U V d1 d2 A B) ≐
      towerEval q F R S X N A := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  let C := polyCrt q F R S N G H U V d1 d2 A B
  have hC_red : Γ ⊢[PRAAx] jetScale q F N one C ≐ C :=
    poly_red_of_trunc q F N C (d1 + d2) pos
      (poly_crt_trunc q F R S N G H U V d1 d2 A B hq hF hR hG hH hdP)
  exact (poly_eval_mod_of_root q F R S X N G d1 C hq hF hR hG hC_red hroot).eqSymm.eqTrans
    ((tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
      (poly_crt_mod_G q F R S N G H U V d1 d2 A B hq hF hR hG hH hd1 h2d hU hV hBez)).eqTrans
      (poly_eval_mod_of_root q F R S X N G d1 A hq hF hR hG hA hroot))

theorem poly_crt_eval_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N H ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyCrt q F R S N G H U V d1 d2 A B) ≐
      towerEval q F R S X N B := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  let C := polyCrt q F R S N G H U V d1 d2 A B
  have hC_red : Γ ⊢[PRAAx] jetScale q F N one C ≐ C :=
    poly_red_of_trunc q F N C (d1 + d2) pos
      (poly_crt_trunc q F R S N G H U V d1 d2 A B hq hF hR hG hH hdP)
  exact (poly_eval_mod_of_root q F R S X N H d2 C hq hF hR hH hC_red hroot).eqSymm.eqTrans
    ((tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
      (poly_crt_mod_H q F R S N G H U V d1 d2 A B hq hF hR hG hH hd2 h2d hU hV hBez)).eqTrans
      (poly_eval_mod_of_root q F R S X N H d2 B hq hF hR hH hB hroot))

/-! ## Section 3: Primary CRT Splitting of Ramified Towers -/

private theorem prtc_jet_power_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetPower q F R S N A m) ≐ jetPower q F R S N A m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_jetScale, subst_jetPower]
  · exact (jet_scale_congr q F N (.eqRefl one) (jet_power_zero q F R S N A)).eqTrans
      ((jet_unit_one q F R S N hq hF hR).eqTrans (jet_power_zero q F R S N A).eqSymm)
  · ipra_step [_ih] with [pos] using [subst_jetScale, subst_jetPower]
    ipra_scope k sh Δ shifting [q, F, R, S, N, A]
    exact (jet_scale_congr q' F' N' (.eqRefl one) (jet_power_succ q' F' R' S' N' A' k)).eqTrans
      ((poly_mul_red q' F' R' S' N' _ A' pos).eqTrans (jet_power_succ q' F' R' S' N' A' k).eqSymm)

private theorem prtc_sub_telescope [ModularCoefficients]
    (q F N X Y Z : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hY : Γ ⊢[PRAAx] jetScale q F N one Y ≐ Y) :
    Γ ⊢[PRAAx] jetAdd q F N (polySub q F N X Y) (polySub q F N Y Z) ≐
      polySub q F N X Z :=
  (jet_add_assoc q F N X (polyNeg q F N Y) (polySub q F N Y Z) pos).eqTrans
    (jet_add_congr q F N (.eqRefl X)
      ((jet_add_assoc q F N (polyNeg q F N Y) Y (polyNeg q F N Z) pos).eqSymm.eqTrans
        ((jet_add_congr q F N
          ((jet_add_comm q F N (polyNeg q F N Y) Y).eqTrans (poly_add_neg q F N Y pos hY))
          (.eqRefl (polyNeg q F N Z))).eqTrans
          (poly_zero_add q F N (polyNeg q F N Z) pos (poly_neg_red q F N Z pos)))))

private theorem prtc_sub_cancel_left [ModularCoefficients]
    (q F N X Y : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X) :
    Γ ⊢[PRAAx] polySub q F N X (jetAdd q F N X Y) ≐ polyNeg q F N Y :=
  (jet_add_congr q F N (.eqRefl X) (poly_neg_add q F N X Y pos)).eqTrans
    ((jet_add_assoc q F N X (polyNeg q F N X) (polyNeg q F N Y) pos).eqSymm.eqTrans
      ((jet_add_congr q F N (poly_add_neg q F N X pos hX) (.eqRefl (polyNeg q F N Y))).eqTrans
        (poly_zero_add q F N (polyNeg q F N Y) pos (poly_neg_red q F N Y pos))))

private theorem prtc_sub_sub_cancel_left [ModularCoefficients]
    (q F N X Y : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X)
    (hY : Γ ⊢[PRAAx] jetScale q F N one Y ≐ Y) :
    Γ ⊢[PRAAx] polySub q F N X (polySub q F N X Y) ≐ Y :=
  (prtc_sub_cancel_left q F N X (polyNeg q F N Y) pos hX).eqTrans
    (poly_neg_neg q F N Y pos hY)

private def polyPowSubActData (q F R S N A B W : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N A) (pairT B W))
omit [Coefficients] in
ipra_subst polyPowSubActData

private def polyPowSubActBase : PTm 1 :=
  let L := fstT (var 0)
  let M := sndT (var 0)
  let qF := fstT L
  let NA := fstT M
  jetZero (fstT qF) (sndT qF) (fstT NA)

private def polyPowSubActStep : PTm 3 :=
  let P := var 2
  let acc := var 1
  let m := var 0
  let L := fstT P
  let M := sndT P
  let qF := fstT L
  let RS := sndT L
  let NA := fstT M
  let BW := sndT M
  let q := fstT qF
  let F := sndT qF
  let R := fstT RS
  let S := sndT RS
  let N := fstT NA
  let A := sndT NA
  let B := fstT BW
  let W := sndT BW
  jetAdd q F N (jetMul q F R S N acc A) (jetMul q F R S N (jetPower q F R S N B m) W)

/-- Witness `W_m` satisfying `A^m - B^m = z · W_m` when `A - B = z · W`. -/
def polyPowSubActWit (q F R S N A B W m : PTm n) : PTm n :=
  ap2 (rec2 polyPowSubActBase polyPowSubActStep) m (polyPowSubActData q F R S N A B W)
omit [Coefficients] in
ipra_subst polyPowSubActWit [subst_ap2, subst_polyPowSubActData]

theorem poly_powSubActWit_congr (q F R S N : PTm n) {A A' B B' W W' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hW : Γ ⊢[PRAAx] W ≐ W') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyPowSubActWit q F R S N A B W m ≐
      polyPowSubActWit q F R S N A' B' W' m' := by
  ipra_congr (polyPowSubActWit (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hA, hB, hW, hm]

theorem poly_powSubActWit_zero (q F R S N A B W : PTm n) :
    Γ ⊢[PRAAx] polyPowSubActWit q F R S N A B W zero ≐ jetZero q F N := by
  refine (rec2_zero polyPowSubActBase polyPowSubActStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyPowSubActBase (polyPowSubActData q F R S N A B W) ≐ _
  ipra_eval [inst1, polyPowSubActBase, polyPowSubActData, subst_jetZero]

theorem poly_powSubActWit_succ (q F R S N A B W m : PTm n) :
    Γ ⊢[PRAAx] polyPowSubActWit q F R S N A B W (succ m) ≐
      jetAdd q F N (jetMul q F R S N (polyPowSubActWit q F R S N A B W m) A)
        (jetMul q F R S N (jetPower q F R S N B m) W) := by
  refine (rec2_succ polyPowSubActBase polyPowSubActStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyPowSubActStep m (polyPowSubActWit q F R S N A B W m)
    (polyPowSubActData q F R S N A B W) ≐ _
  ipra_eval [polyPowSubActStep, polyPowSubActData, subst_jetAdd, subst_jetMul, subst_jetPower]

theorem poly_sub_power_of_sub_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A B z W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hsub : Γ ⊢[PRAAx] polySub q F N A B ≐ jetAct q F R S N z W) :
    Γ ⊢[PRAAx] polySub q F N (jetPower q F R S N A m) (jetPower q F R S N B m) ≐
      jetAct q F R S N z (polyPowSubActWit q F R S N A B W m) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polySub, subst_jetPower, subst_jetAct, subst_polyPowSubActWit]
  · refine (poly_sub_congr q F N (jet_power_zero q F R S N A) (jet_power_zero q F R S N B)).eqTrans ?_
    exact (poly_add_neg q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR)).eqTrans
      ((poly_act_zero_poly q F R S N z pos).eqSymm.eqTrans
        (jet_act_congr q F R S N (.eqRefl z) (poly_powSubActWit_zero q F R S N A B W).eqSymm))
  · ipra_step [ih] with [hq, hF, hR, hsub]
      using [subst_polySub, subst_jetPower, subst_jetAct, subst_polyPowSubActWit]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, A, B, z, W]
    have pos' := le_trans Common.one_le_two hq
    let Am := jetPower q' F' R' S' N' A' m'
    let Bm := jetPower q' F' R' S' N' B' m'
    let acc := polyPowSubActWit q' F' R' S' N' A' B' W' m'
    have hL : _ ⊢[PRAAx] polySub q' F' N' (jetMul q' F' R' S' N' Am A') (jetMul q' F' R' S' N' Bm A') ≐
        jetAct q' F' R' S' N' z' (jetMul q' F' R' S' N' acc A') :=
      (poly_mul_sub_left q' F' R' S' N' Am Bm A' pos').eqSymm.eqTrans
        ((jet_mul_congr q' F' R' S' N' ih (.eqRefl A')).eqTrans
          (jet_act_mul q' F' R' S' N' z' acc A' hq hF hR))
    have hR_t : _ ⊢[PRAAx] polySub q' F' N' (jetMul q' F' R' S' N' Bm A') (jetMul q' F' R' S' N' Bm B') ≐
        jetAct q' F' R' S' N' z' (jetMul q' F' R' S' N' Bm W') :=
      (poly_mul_sub_right q' F' R' S' N' Bm A' B' pos' hF).eqSymm.eqTrans
        ((jet_mul_congr q' F' R' S' N' (.eqRefl Bm) hsub).eqTrans
          ((jet_mul_comm q' F' R' S' N' Bm (jetAct q' F' R' S' N' z' W') pos' hF).eqTrans
            ((jet_act_mul q' F' R' S' N' z' W' Bm hq hF hR).eqTrans
              (jet_act_congr q' F' R' S' N' (.eqRefl z')
                (jet_mul_comm q' F' R' S' N' W' Bm pos' hF)))))
    have htel := (prtc_sub_telescope q' F' N' (jetMul q' F' R' S' N' Am A')
      (jetMul q' F' R' S' N' Bm A') (jetMul q' F' R' S' N' Bm B') pos'
      (poly_mul_red q' F' R' S' N' Bm A' pos')).eqSymm.eqTrans
      ((jet_add_congr q' F' N' hL hR_t).eqTrans
        ((poly_act_add_poly q' F' R' S' N' z' _ _ pos').eqSymm.eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl z')
            (poly_powSubActWit_succ q' F' R' S' N' A' B' W' m').eqSymm)))
    exact (poly_sub_congr q' F' N' (jet_power_succ q' F' R' S' N' A' m')
      (jet_power_succ q' F' R' S' N' B' m')).eqTrans htel

/-- Lifted left primary factor `G ≡ G0^D1 (mod z)` in `P = G · H`. -/
def polyRamifiedSplitG (q F R S N P d1 d2 D1 D2 _z K G0 H0 U0 _V0 _A0 _B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  henselFactorG q F R S N P (d1 * D1) (d2 * D2) GD1 HD2 U2 V2 K
omit [Coefficients] in
ipra_subst polyRamifiedSplitG [subst_henselFactorG, subst_jetPower,
  subst_polyBezoutPowU, subst_polyBezoutPowV, PTm.subst_mul]

/-- Lifted right primary factor `H ≡ H0^D2 (mod z)` in `P = G · H`. -/
def polyRamifiedSplitH (q F R S N P d1 d2 D1 D2 _z K G0 H0 U0 _V0 _A0 _B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  henselFactorH q F R S N P (d1 * D1) (d2 * D2) GD1 HD2 U2 V2 K
omit [Coefficients] in
ipra_subst polyRamifiedSplitH [subst_henselFactorH, subst_jetPower,
  subst_polyBezoutPowU, subst_polyBezoutPowV, PTm.subst_mul]

/-- Lifted CRT Bézout cofactor `U` for `(G, H)`. -/
def polyRamifiedSplitU (q F R S N P d1 d2 D1 D2 _z K G0 H0 U0 _V0 _A0 _B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  henselFactorU q F R S N P (d1 * D1) (d2 * D2) GD1 HD2 U2 V2 K
omit [Coefficients] in
ipra_subst polyRamifiedSplitU [subst_henselFactorU, subst_jetPower,
  subst_polyBezoutPowU, subst_polyBezoutPowV, PTm.subst_mul]

/-- Lifted CRT Bézout cofactor `V` for `(G, H)`. -/
def polyRamifiedSplitV (q F R S N P d1 d2 D1 D2 _z K G0 H0 U0 _V0 _A0 _B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  henselFactorV q F R S N P (d1 * D1) (d2 * D2) GD1 HD2 U2 V2 K
omit [Coefficients] in
ipra_subst polyRamifiedSplitV [subst_henselFactorV, subst_jetPower,
  subst_polyBezoutPowU, subst_polyBezoutPowV, PTm.subst_mul]

/-- Truncated ramified perturbation polynomial `PertG` with `G = G0^D1 - z · PertG`. -/
def polyRamifiedSplitPertG (q F R S N P d1 d2 D1 D2 z K G0 H0 U0 _V0 A0 B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  let W2 := polyBezoutPowWit q F R S N G0 H0 d1 d2 z B0 D1 D2
  polyTrunc q F N
    (polyNeg q F N
      (henselFactorWitCG q F R S N P (d1 * D1) (d2 * D2) z GD1 HD2 U2 V2 A0 W2 K))
    (d1 * D1)
omit [Coefficients] in
ipra_subst polyRamifiedSplitPertG [subst_polyTrunc, subst_polyNeg, subst_henselFactorWitCG,
  subst_jetPower, subst_polyBezoutPowU, subst_polyBezoutPowV, subst_polyBezoutPowWit, PTm.subst_mul]

/-- Truncated ramified perturbation polynomial `PertH` with `H = H0^D2 - z · PertH`. -/
def polyRamifiedSplitPertH (q F R S N P d1 d2 D1 D2 z K G0 H0 U0 _V0 A0 B0 : PTm n) : PTm n :=
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  let W2 := polyBezoutPowWit q F R S N G0 H0 d1 d2 z B0 D1 D2
  polyTrunc q F N
    (polyNeg q F N
      (henselFactorWitCH q F R S N P (d1 * D1) (d2 * D2) z GD1 HD2 U2 V2 A0 W2 K))
    (d2 * D2)
omit [Coefficients] in
ipra_subst polyRamifiedSplitPertH [subst_polyTrunc, subst_polyNeg, subst_henselFactorWitCH,
  subst_jetPower, subst_polyBezoutPowU, subst_polyBezoutPowV, subst_polyBezoutPowWit, PTm.subst_mul]

/-- Hensel primary splitting of a polynomial into coprime ramified tower factors
`G = polyRamifiedMod G0 D1 z PertG` and `H = polyRamifiedMod H0 D2 z PertH`. -/
theorem poly_ramified_primary_split [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 * D1 + d2 * D2))
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P
      (jetMul q F R S N (jetPower q F R S N G0 D1) (jetPower q F R S N H0 D2)) ≐
      jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let G := polyRamifiedSplitG q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    let H := polyRamifiedSplitH q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    let U := polyRamifiedSplitU q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    let V := polyRamifiedSplitV q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    let PertG := polyRamifiedSplitPertG q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    let PertH := polyRamifiedSplitPertH q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    Γ ⊢[PRAAx] polyMonic q F R S N G (d1 * D1) ⋏
      polyMonic q F R S N H (d2 * D2) ⋏
      polyTrunc q F N U (d2 * D2) ≐ U ⋏
      polyTrunc q F N V (d1 * D1) ≐ V ⋏
      P ≐ jetMul q F R S N G H ⋏
      jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐ jetUnit q F R S N ⋏
      polyTrunc q F N PertG (d1 * D1) ≐ PertG ⋏
      polyTrunc q F N PertH (d2 * D2) ≐ PertH ⋏
      G ≐ polyRamifiedMod q F R S N G0 D1 z PertG ⋏
      H ≐ polyRamifiedMod q F R S N H0 D2 z PertH := by
  intro G H U V PertG PertH
  have pos := le_trans Common.one_le_two hq
  let GD1 := jetPower q F R S N G0 D1
  let HD2 := jetPower q F R S N H0 D2
  let U2 := polyBezoutPowU q F R S N G0 H0 d1 d2 U0 D1 D2
  let V2 := polyBezoutPowV q F R S N G0 H0 d1 d2 U0 D1 D2
  let W2 := polyBezoutPowWit q F R S N G0 H0 d1 d2 z B0 D1 D2
  let CG := henselFactorWitCG q F R S N P (d1 * D1) (d2 * D2) z GD1 HD2 U2 V2 A0 W2 K
  let CH := henselFactorWitCH q F R S N P (d1 * D1) (d2 * D2) z GD1 HD2 U2 V2 A0 W2 K
  have hd1D1 : Γ ⊢[PRAAx] le one (d1 * D1) := prtc_le_one_mul d1 D1 hd1 hD1
  have h2d : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2)) N :=
    prtc_le_two_mul_of_add_one (d1 * D1 + d2 * D2) one N hN
  have hlt_sum : Γ ⊢[PRAAx] lt (d1 * D1 + d2 * D2) N :=
    prtc_lt_of_two_mul_add_one (d1 * D1 + d2 * D2) N hN
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) hlt_sum
  have hGD1_mon := poly_monic_power q F R S N G0 d1 D1 hq hF hR hN0 hG0
    (le_trans (Common.succ_le_succ (le_add_right (d1 * D1) (d2 * D2))) hlt_sum)
  have hHD2_mon := poly_monic_power q F R S N H0 d2 D2 hq hF hR hN0 hH0
    (le_trans (Common.succ_le_succ (le_add_left (d2 * D2) (d1 * D1))) hlt_sum)
  have hBez2 := poly_bezout_pow_mod_act q F R S N G0 H0 d1 d2 U0 V0 z B0 D1 D2
    hq hF hR hG0 hH0 hd1 hd2 hD1 hD2 hN hU0 hV0 hEB0
  have hl := hensel_factor_lift q F R S N P (d1 * D1) (d2 * D2) z K GD1 HD2 U2 V2 A0 W2
    hq hF hR hz hzK hd1D1 h2d hP_mon.andE₂.andE₁ hGD1_mon hHD2_mon.andE₂.andE₁
    hBez2.andE₁ hBez2.andE₂.andE₁ hE0 hBez2.andE₂.andE₂.andE₂
  have hGm := hl.andE₁
  have hHt := hl.andE₂.andE₁
  have hU := hl.andE₂.andE₂.andE₁
  have hV := hl.andE₂.andE₂.andE₂.andE₁
  have hPeq := hl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBezeq := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hGc := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hHc := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hHm := hensel_factor_monic_cofactor q F R S N P G H (d1 * D1) (d2 * D2)
    hq hF hR hP_mon hGm hHt hPeq
  have hPertG_tr : Γ ⊢[PRAAx] polyTrunc q F N PertG (d1 * D1) ≐ PertG :=
    poly_trunc_idemp q F N (polyNeg q F N CG) (d1 * D1) pos
  have hPertH_tr : Γ ⊢[PRAAx] polyTrunc q F N PertH (d2 * D2) ≐ PertH :=
    poly_trunc_idemp q F N (polyNeg q F N CH) (d2 * D2) pos
  have hGD1_red := prtc_jet_power_red q F R S N G0 D1 hq hF hR
  have hG_red := poly_red_of_trunc q F N G (succ (d1 * D1)) pos hGm.andE₂.andE₁
  have hsubG_lt := prtc_sub_monic_trunc q F R S N GD1 G (d1 * D1) hq hF hR hGD1_mon hGm
  have hsubG_neg : Γ ⊢[PRAAx] polySub q F N GD1 G ≐ jetAct q F R S N z (polyNeg q F N CG) :=
    (poly_sub_congr q F N (.eqRefl GD1) hGc).eqTrans
      ((prtc_sub_cancel_left q F N GD1 (jetAct q F R S N z CG) pos hGD1_red).eqTrans
        (poly_act_neg_poly q F R S N z CG pos hF).eqSymm)
  have hzPertG : Γ ⊢[PRAAx] jetAct q F R S N z PertG ≐ polySub q F N GD1 G :=
    (prtc_trunc_act_comm q F R S N z (polyNeg q F N CG) (d1 * D1) hq hF).eqSymm.eqTrans
      ((poly_trunc_congr q F N hsubG_neg.eqSymm (.eqRefl (d1 * D1))).eqTrans hsubG_lt)
  have hG_ram : Γ ⊢[PRAAx] G ≐ polyRamifiedMod q F R S N G0 D1 z PertG :=
    (prtc_sub_sub_cancel_left q F N GD1 G pos hGD1_red hG_red).eqSymm.eqTrans
      (poly_sub_congr q F N (.eqRefl GD1) hzPertG.eqSymm)
  have hHD2_red := prtc_jet_power_red q F R S N H0 D2 hq hF hR
  have hH_red := poly_red_of_trunc q F N H (succ (d2 * D2)) pos hHm.andE₂.andE₁
  have hsubH_lt := prtc_sub_monic_trunc q F R S N HD2 H (d2 * D2) hq hF hR hHD2_mon hHm
  have hsubH_neg : Γ ⊢[PRAAx] polySub q F N HD2 H ≐ jetAct q F R S N z (polyNeg q F N CH) :=
    (poly_sub_congr q F N (.eqRefl HD2) hHc).eqTrans
      ((prtc_sub_cancel_left q F N HD2 (jetAct q F R S N z CH) pos hHD2_red).eqTrans
        (poly_act_neg_poly q F R S N z CH pos hF).eqSymm)
  have hzPertH : Γ ⊢[PRAAx] jetAct q F R S N z PertH ≐ polySub q F N HD2 H :=
    (prtc_trunc_act_comm q F R S N z (polyNeg q F N CH) (d2 * D2) hq hF).eqSymm.eqTrans
      ((poly_trunc_congr q F N hsubH_neg.eqSymm (.eqRefl (d2 * D2))).eqTrans hsubH_lt)
  have hH_ram : Γ ⊢[PRAAx] H ≐ polyRamifiedMod q F R S N H0 D2 z PertH :=
    (prtc_sub_sub_cancel_left q F N HD2 H pos hHD2_red hH_red).eqSymm.eqTrans
      (poly_sub_congr q F N (.eqRefl HD2) hzPertH.eqSymm)
  exact .andI hGm (.andI hHm (.andI hU (.andI hV (.andI hPeq (.andI hBezeq
    (.andI hPertG_tr (.andI hPertH_tr (.andI hG_ram hH_ram))))))))

theorem poly_ramified_primary_split_nilp_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 * D1 + d2 * D2))
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P
      (jetMul q F R S N (jetPower q F R S N G0 D1) (jetPower q F R S N H0 D2)) ≐
      jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let G := polyRamifiedSplitG q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    Γ ⊢[PRAAx] polyModPow q F R S N G (d1 * D1) G0 (D1 * K) ≐ jetZero q F N := by
  intro G
  have hsp := poly_ramified_primary_split q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hd2 hD1 hD2 hN hP_mon hG0 hH0 hU0 hV0 hE0 hEB0
  have hPertG_tr := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hG_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hN_G : Γ ⊢[PRAAx] le (two * (d1 * D1) + one) N :=
    le_trans (add_le_add_right one
      (prtc_mul_le_mul_left two (d1 * D1) (d1 * D1 + d2 * D2) (le_add_right _ _))) hN
  have hnilp := poly_ramified_param_nilpotent q F R S N G0 d1 D1 z K
    (polyRamifiedSplitPertG q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0)
    hq hF hR hG0 hd1 hD1 hPertG_tr hN_G hzK
  ipra_rw [hG_ram] using [subst_polyModPow]
  exact hnilp

theorem poly_ramified_primary_split_nilp_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 * D1 + d2 * D2))
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P
      (jetMul q F R S N (jetPower q F R S N G0 D1) (jetPower q F R S N H0 D2)) ≐
      jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let H := polyRamifiedSplitH q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    Γ ⊢[PRAAx] polyModPow q F R S N H (d2 * D2) H0 (D2 * K) ≐ jetZero q F N := by
  intro H
  have hsp := poly_ramified_primary_split q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hd2 hD1 hD2 hN hP_mon hG0 hH0 hU0 hV0 hE0 hEB0
  have hPertH_tr := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hN_H : Γ ⊢[PRAAx] le (two * (d2 * D2) + one) N :=
    le_trans (add_le_add_right one
      (prtc_mul_le_mul_left two (d2 * D2) (d1 * D1 + d2 * D2) (le_add_left _ _))) hN
  have hnilp := poly_ramified_param_nilpotent q F R S N H0 d2 D2 z K
    (polyRamifiedSplitPertH q F R S N P d1 d2 D1 D2 z K G0 H0 U0 V0 A0 B0)
    hq hF hR hH0 hd2 hD2 hPertH_tr hN_H hzK
  ipra_rw [hH_ram] using [subst_polyModPow]
  exact hnilp

/-- CRT splitting of a single ramified tower polynomial `polyRamifiedMod f0 D z Up` when
`f0 ≡ G0 · H0 (mod z)` with coprime residue factors `(G0, H0)`. -/
theorem poly_ramifiedMod_crt_split [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 d1 d2 D z K Up G0 H0 U0 V0 A0 B0 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D + d2 * D) + one) N)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 (d1 + d2))
    (hUp : Γ ⊢[PRAAx] polyTrunc q F N Up ((d1 + d2) * D) ≐ Up)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q F R S N H0 d2)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hf0_split : Γ ⊢[PRAAx] polySub q F N f0 (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let P := polyRamifiedMod q F R S N f0 D z Up
    let A_split := polySub q F N (polyPowSubActWit q F R S N f0 (jetMul q F R S N G0 H0) A0 D) Up
    let G := polyRamifiedSplitG q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let H := polyRamifiedSplitH q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let U := polyRamifiedSplitU q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let V := polyRamifiedSplitV q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let PertG := polyRamifiedSplitPertG q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let PertH := polyRamifiedSplitPertH q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    let C := polyCrt q F R S N G H U V (d1 * D) (d2 * D) A B
    Γ ⊢[PRAAx] polyMonic q F R S N G (d1 * D) ⋏
      polyMonic q F R S N H (d2 * D) ⋏
      P ≐ jetMul q F R S N G H ⋏
      polyMod q F R S N G (d1 * D) C ≐ polyMod q F R S N G (d1 * D) A ⋏
      polyMod q F R S N H (d2 * D) C ≐ polyMod q F R S N H (d2 * D) B ⋏
      G ≐ polyRamifiedMod q F R S N G0 D z PertG ⋏
      H ≐ polyRamifiedMod q F R S N H0 D z PertH ⋏
      polyModPow q F R S N G (d1 * D) G0 (D * K) ≐ jetZero q F N ⋏
      polyModPow q F R S N H (d2 * D) H0 (D * K) ≐ jetZero q F N := by
  intro P A_split G H U V PertG PertH C
  have pos := le_trans Common.one_le_two hq
  have hdeg_mul : Γ ⊢[PRAAx] (d1 + d2) * D ≐ d1 * D + d2 * D := by ipra_ring
  have hlt_mul : Γ ⊢[PRAAx] lt ((d1 + d2) * D) N :=
    lt_congr hdeg_mul.eqSymm (.eqRefl N) (prtc_lt_of_two_mul_add_one (d1 * D + d2 * D) N hN)
  have hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 * D + d2 * D) :=
    poly_monic_congr_both q F R S N (.eqRefl P) hdeg_mul
      (poly_ramifiedMod_monic q F R S N f0 (d1 + d2) D z Up hq hF hR hf0 hD hlt_mul hUp)
  let W := polyPowSubActWit q F R S N f0 (jetMul q F R S N G0 H0) A0 D
  have hfD_diff : Γ ⊢[PRAAx]
      polySub q F N (jetPower q F R S N f0 D) (jetPower q F R S N (jetMul q F R S N G0 H0) D) ≐
      jetAct q F R S N z W :=
    poly_sub_power_of_sub_act q F R S N f0 (jetMul q F R S N G0 H0) z A0 D hq hF hR hf0_split
  have hpow_fac : Γ ⊢[PRAAx] jetPower q F R S N (jetMul q F R S N G0 H0) D ≐
      jetMul q F R S N (jetPower q F R S N G0 D) (jetPower q F R S N H0 D) :=
    prtc_jet_power_mul q F R S N G0 H0 D hq hF hR
  let fD := jetPower q F R S N f0 D
  let GDHD := jetMul q F R S N (jetPower q F R S N G0 D) (jetPower q F R S N H0 D)
  let nUp := polyNeg q F N (jetAct q F R S N z Up)
  let nGH := polyNeg q F N GDHD
  have hre : Γ ⊢[PRAAx] polySub q F N P GDHD ≐
      jetAdd q F N (polySub q F N fD GDHD) nUp :=
    (jet_add_assoc q F N fD nUp nGH pos).eqTrans
      ((jet_add_congr q F N (.eqRefl fD) (jet_add_comm q F N nUp nGH)).eqTrans
        (jet_add_assoc q F N fD nGH nUp pos).eqSymm)
  have hE0 : Γ ⊢[PRAAx] polySub q F N P GDHD ≐ jetAct q F R S N z A_split :=
    hre.eqTrans
      ((jet_add_congr q F N
        ((poly_sub_congr q F N (.eqRefl fD) hpow_fac.eqSymm).eqTrans hfD_diff)
        (poly_act_neg_poly q F R S N z Up pos hF).eqSymm).eqTrans
        (poly_act_add_poly q F R S N z W (polyNeg q F N Up) pos).eqSymm)
  have hsp := poly_ramified_primary_split q F R S N P d1 d2 D D z K G0 H0 U0 V0 A_split B0
    hq hF hR hz hzK hd1 hd2 hD hD hN hP_mon hG0 hH0 hU0 hV0 hE0 hEB0
  have hGm := hsp.andE₁
  have hHm := hsp.andE₂.andE₁
  have hUt := hsp.andE₂.andE₂.andE₁
  have hVt := hsp.andE₂.andE₂.andE₂.andE₁
  have hPeq := hsp.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBezeq := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hG_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have h2d := prtc_le_two_mul_of_add_one (d1 * D + d2 * D) one N hN
  have hcG := poly_crt_mod_G q F R S N G H U V (d1 * D) (d2 * D) A B
    hq hF hR hGm hHm (prtc_le_one_mul d1 D hd1 hD) h2d hUt hVt hBezeq
  have hcH := poly_crt_mod_H q F R S N G H U V (d1 * D) (d2 * D) A B
    hq hF hR hGm hHm (prtc_le_one_mul d2 D hd2 hD) h2d hUt hVt hBezeq
  have hnilpL := poly_ramified_primary_split_nilp_left q F R S N P d1 d2 D D z K G0 H0 U0 V0
    A_split B0 hq hF hR hz hzK hd1 hd2 hD hD hN hP_mon hG0 hH0 hU0 hV0 hE0 hEB0
  have hnilpR := poly_ramified_primary_split_nilp_right q F R S N P d1 d2 D D z K G0 H0 U0 V0
    A_split B0 hq hF hR hz hzK hd1 hd2 hD hD hN hP_mon hG0 hH0 hU0 hV0 hE0 hEB0
  exact .andI hGm (.andI hHm (.andI hPeq (.andI hcG (.andI hcH
    (.andI hG_ram (.andI hH_ram (.andI hnilpL hnilpR)))))))

/-- `p^k`-adic specialization of `poly_ramified_primary_split`. -/
theorem poly_padic_ramified_primary_split [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 D1 D2 G0 H0 U0 V0 A0 B0 A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2) + one) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N P (d1 * D1 + d2 * D2))
    (hG0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N H0 d2)
    (hU0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub (pw p k) F N P
      (jetMul (pw p k) F R S N (jetPower (pw p k) F R S N G0 D1)
        (jetPower (pw p k) F R S N H0 D2)) ≐ jetScale (pw p k) F N p A0)
    (hEB0 : Γ ⊢[PRAAx] polySub (pw p k) F N
      (jetAdd (pw p k) F N (jetMul (pw p k) F R S N U0 G0) (jetMul (pw p k) F R S N V0 H0))
      (jetUnit (pw p k) F R S N) ≐ jetScale (pw p k) F N p B0) :
    let q := pw p k
    let z := coeffScale q F p (coeffUnit q F R S)
    let G := polyRamifiedSplitG q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let H := polyRamifiedSplitH q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let U := polyRamifiedSplitU q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let V := polyRamifiedSplitV q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let PertG := polyRamifiedSplitPertG q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let PertH := polyRamifiedSplitPertH q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    let C := polyCrt q F R S N G H U V (d1 * D1) (d2 * D2) A B
    Γ ⊢[PRAAx] polyMonic q F R S N G (d1 * D1) ⋏
      polyMonic q F R S N H (d2 * D2) ⋏
      P ≐ jetMul q F R S N G H ⋏
      polyMod q F R S N G (d1 * D1) C ≐ polyMod q F R S N G (d1 * D1) A ⋏
      polyMod q F R S N H (d2 * D2) C ≐ polyMod q F R S N H (d2 * D2) B ⋏
      G ≐ polyRamifiedMod q F R S N G0 D1 z PertG ⋏
      H ≐ polyRamifiedMod q F R S N H0 D2 z PertH ⋏
      polyModPow q F R S N G (d1 * D1) G0 (D1 * k) ≐ jetZero q F N ⋏
      polyModPow q F R S N H (d2 * D2) H0 (D2 * k) ≐ jetZero q F N := by
  intro q z G H U V PertG PertH C
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  have hE0' := hE0.eqTrans (poly_act_scale_unit q F R S N p A0 hq hF hR).eqSymm
  have hEB0' := hEB0.eqTrans (poly_act_scale_unit q F R S N p B0 hq hF hR).eqSymm
  have hsp := poly_ramified_primary_split q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hd2 hD1 hD2 hN hP_mon hG0 hH0 hU0 hV0 hE0' hEB0'
  have hGm := hsp.andE₁
  have hHm := hsp.andE₂.andE₁
  have hUt := hsp.andE₂.andE₂.andE₁
  have hVt := hsp.andE₂.andE₂.andE₂.andE₁
  have hPeq := hsp.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBezeq := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hG_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH_ram := hsp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have h2d := prtc_le_two_mul_of_add_one (d1 * D1 + d2 * D2) one N hN
  have hcG := poly_crt_mod_G q F R S N G H U V (d1 * D1) (d2 * D2) A B
    hq hF hR hGm hHm (prtc_le_one_mul d1 D1 hd1 hD1) h2d hUt hVt hBezeq
  have hcH := poly_crt_mod_H q F R S N G H U V (d1 * D1) (d2 * D2) A B
    hq hF hR hGm hHm (prtc_le_one_mul d2 D2 hd2 hD2) h2d hUt hVt hBezeq
  have hnilpL := poly_ramified_primary_split_nilp_left q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0
    A0 B0 hq hF hR hz hzK hd1 hd2 hD1 hD2 hN hP_mon hG0 hH0 hU0 hV0 hE0' hEB0'
  have hnilpR := poly_ramified_primary_split_nilp_right q F R S N P d1 d2 D1 D2 z k G0 H0 U0 V0
    A0 B0 hq hF hR hz hzK hd1 hd2 hD1 hD2 hN hP_mon hG0 hH0 hU0 hV0 hE0' hEB0'
  exact .andI hGm (.andI hHm (.andI hPeq (.andI hcG (.andI hcH
    (.andI hG_ram (.andI hH_ram (.andI hnilpL hnilpR)))))))

/-! ## Section 4: Residual Projection, Root Splitting/Recombination, and Tower Embedding CRT -/

private theorem prtc_crt_congr_mod (q F R S N U V d1 d2 A B : PTm n) {G G' H H' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hH : Γ ⊢[PRAAx] H ≐ H') :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 A B ≐
      polyCrt q F R S N G' H' U V d1 d2 A B := by
  ipra_congr (polyCrt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, hH,
      .eqRefl U, .eqRefl V, .eqRefl d1, .eqRefl d2, .eqRefl A, .eqRefl B]

private theorem prtc_polyMod_congr_mod (q F R S N d A : PTm n) {G G' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') :
    Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ polyMod q F R S N G' d A := by
  ipra_congr (polyMod (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, .eqRefl d, .eqRefl A]

theorem poly_ramifiedResProj_crt_left [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 G H U V d1 D1 d2 D2 z PertG I1 A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hG0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G0 d1)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hD1 : Γ ⊢[PRAAx] le one D1)
    (hPertG : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N PertG (d1 * D1) ≐ PertG)
    (hG_ram : Γ ⊢[PRAAx] G ≐ polyRamifiedMod q₁ F₁ R₁ S₁ N G0 D1 z PertG)
    (hH : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N H (d2 * D2))
    (h2d : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U (d2 * D2) ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N V (d1 * D1) ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q₁ F₁ N (jetMul q₁ F₁ R₁ S₁ N U G) (jetMul q₁ F₁ R₁ S₁ N V H) ≐
      jetUnit q₁ F₁ R₁ S₁ N)
    (hID1 : Γ ⊢[PRAAx] le I1 D1) :
    let C := polyCrt q₁ F₁ R₁ S₁ N G H U V (d1 * D1) (d2 * D2) A B
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N G0 d1 I1 C ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N G0 d1 I1 A := by
  intro C
  have hd1D1 : Γ ⊢[PRAAx] le one (d1 * D1) := prtc_le_one_mul d1 D1 hd1 hD1
  have hlt_sum : Γ ⊢[PRAAx] lt (d1 * D1 + d2 * D2) N :=
    prtc_lt_double_of_one (d1 * D1 + d2 * D2) N (le_trans hd1D1 (le_add_right _ _)) h2d
  have hdeg1 : Γ ⊢[PRAAx] lt (d1 * D1) N :=
    le_trans (Common.succ_le_succ (le_add_right (d1 * D1) (d2 * D2))) hlt_sum
  have hGm_ram := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N G0 d1 D1 z PertG hq₁ hF₁ hR₁ hG0 hD1 hdeg1 hPertG
  have hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G (d1 * D1) :=
    poly_monic_congr_both q₁ F₁ R₁ S₁ N hG_ram.eqSymm (.eqRefl (d1 * D1)) hGm_ram
  have hcG : Γ ⊢[PRAAx] polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N G0 D1 z PertG) (d1 * D1) C ≐
      polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N G0 D1 z PertG) (d1 * D1) A :=
    (prtc_polyMod_congr_mod q₁ F₁ R₁ S₁ N (d1 * D1) C hG_ram.eqSymm).eqTrans
      ((poly_crt_mod_G q₁ F₁ R₁ S₁ N G H U V (d1 * D1) (d2 * D2) A B
        hq₁ hF₁ hR₁ hG hH hd1D1 h2d hU hV hBez).eqTrans
        (prtc_polyMod_congr_mod q₁ F₁ R₁ S₁ N (d1 * D1) A hG_ram))
  exact (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 d1 D1 z PertG C I1
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hG0 hD1 hdeg1 hPertG hID1).eqSymm.eqTrans
    ((poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N G0 d1 I1 hcG).eqTrans
      (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 d1 D1 z PertG A I1
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hG0 hD1 hdeg1 hPertG hID1))

theorem poly_ramifiedResProj_crt_right [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N H0 G H U V d1 D1 d2 D2 z PertH I2 A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hH0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N H0 d2)
    (hd2 : Γ ⊢[PRAAx] le one d2) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hPertH : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N PertH (d2 * D2) ≐ PertH)
    (hH_ram : Γ ⊢[PRAAx] H ≐ polyRamifiedMod q₁ F₁ R₁ S₁ N H0 D2 z PertH)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G (d1 * D1))
    (h2d : Γ ⊢[PRAAx] le (two * (d1 * D1 + d2 * D2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U (d2 * D2) ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N V (d1 * D1) ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q₁ F₁ N (jetMul q₁ F₁ R₁ S₁ N U G) (jetMul q₁ F₁ R₁ S₁ N V H) ≐
      jetUnit q₁ F₁ R₁ S₁ N)
    (hID2 : Γ ⊢[PRAAx] le I2 D2) :
    let C := polyCrt q₁ F₁ R₁ S₁ N G H U V (d1 * D1) (d2 * D2) A B
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N H0 d2 I2 C ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N H0 d2 I2 B := by
  intro C
  have hd2D2 : Γ ⊢[PRAAx] le one (d2 * D2) := prtc_le_one_mul d2 D2 hd2 hD2
  have hlt_sum : Γ ⊢[PRAAx] lt (d1 * D1 + d2 * D2) N :=
    prtc_lt_double_of_one (d1 * D1 + d2 * D2) N (le_trans hd2D2 (le_add_left _ _)) h2d
  have hdeg2 : Γ ⊢[PRAAx] lt (d2 * D2) N :=
    le_trans (Common.succ_le_succ (le_add_left (d2 * D2) (d1 * D1))) hlt_sum
  have hHm_ram := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N H0 d2 D2 z PertH hq₁ hF₁ hR₁ hH0 hD2 hdeg2 hPertH
  have hH : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N H (d2 * D2) :=
    poly_monic_congr_both q₁ F₁ R₁ S₁ N hH_ram.eqSymm (.eqRefl (d2 * D2)) hHm_ram
  have hcH : Γ ⊢[PRAAx] polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N H0 D2 z PertH) (d2 * D2) C ≐
      polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N H0 D2 z PertH) (d2 * D2) B :=
    (prtc_polyMod_congr_mod q₁ F₁ R₁ S₁ N (d2 * D2) C hH_ram.eqSymm).eqTrans
      ((poly_crt_mod_H q₁ F₁ R₁ S₁ N G H U V (d1 * D1) (d2 * D2) A B
        hq₁ hF₁ hR₁ hG hH hd2D2 h2d hU hV hBez).eqTrans
        (prtc_polyMod_congr_mod q₁ F₁ R₁ S₁ N (d2 * D2) B hH_ram))
  exact (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N H0 d2 D2 z PertH C I2
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hH0 hD2 hdeg2 hPertH hID2).eqSymm.eqTrans
    ((poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N H0 d2 I2 hcH).eqTrans
      (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N H0 d2 D2 z PertH B I2
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hH0 hD2 hdeg2 hPertH hID2))

theorem poly_ramifiedResProj_crt [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 H0 G H U V d1 D1 d2 D2 z PertG PertH A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hG0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N H0 d2)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD2 : Γ ⊢[PRAAx] le one D2)
    (hdeg : Γ ⊢[PRAAx] lt (d1 * D1 + d2 * D2) N)
    (hPertG : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N PertG (d1 * D1) ≐ PertG)
    (hPertH : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N PertH (d2 * D2) ≐ PertH)
    (hG_ram : Γ ⊢[PRAAx] G ≐ polyRamifiedMod q₁ F₁ R₁ S₁ N G0 D1 z PertG)
    (hH_ram : Γ ⊢[PRAAx] H ≐ polyRamifiedMod q₁ F₁ R₁ S₁ N H0 D2 z PertH) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCrt q₁ F₁ R₁ S₁ N G H U V (d1 * D1) (d2 * D2) A B) ≐
      polyCrt q₂ F₂ R₂ S₂ N
        (jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x G0) D1)
        (jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x H0) D2)
        (jetMap φ N x U) (jetMap φ N x V) (d1 * D1) (d2 * D2)
        (jetMap φ N x A) (jetMap φ N x B) := by
  have hdeg1 : Γ ⊢[PRAAx] lt (d1 * D1) N :=
    le_trans (Common.succ_le_succ (le_add_right (d1 * D1) (d2 * D2))) hdeg
  have hdeg2 : Γ ⊢[PRAAx] lt (d2 * D2) N :=
    le_trans (Common.succ_le_succ (le_add_left (d2 * D2) (d1 * D1))) hdeg
  have hGm := poly_monic_congr_both q₁ F₁ R₁ S₁ N hG_ram.eqSymm (.eqRefl (d1 * D1))
    (poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N G0 d1 D1 z PertG hq₁ hF₁ hR₁ hG0 hD1 hdeg1 hPertG)
  have hHm := poly_monic_congr_both q₁ F₁ R₁ S₁ N hH_ram.eqSymm (.eqRefl (d2 * D2))
    (poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N H0 d2 D2 z PertH hq₁ hF₁ hR₁ hH0 hD2 hdeg2 hPertH)
  have hG0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 d1
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG0
  have hH0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N H0 d2
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hH0
  have hG_map : Γ ⊢[PRAAx] jetMap φ N x G ≐ jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x G0) D1 :=
    (jet_map_congr φ N x hG_ram).eqTrans
      ((jet_map_polyRamifiedMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G0 D1 z PertG
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans
        (poly_ramifiedMod_zero_pert q₂ F₂ R₂ S₂ N (jetMap φ N x G0) D1 d1 (inst2 φ z x)
          (jetMap φ N x PertG) hq₂ hF₂ hR₂ hG0'.andE₂.andE₁ hz0))
  have hH_map : Γ ⊢[PRAAx] jetMap φ N x H ≐ jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x H0) D2 :=
    (jet_map_congr φ N x hH_ram).eqTrans
      ((jet_map_polyRamifiedMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N H0 D2 z PertH
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans
        (poly_ramifiedMod_zero_pert q₂ F₂ R₂ S₂ N (jetMap φ N x H0) D2 d2 (inst2 φ z x)
          (jetMap φ N x PertH) hq₂ hF₂ hR₂ hH0'.andE₂.andE₁ hz0))
  exact (jet_map_polyCrt φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G H U V (d1 * D1) (d2 * D2) A B
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hGm hHm hdeg).eqTrans
    (prtc_crt_congr_mod q₂ F₂ R₂ S₂ N (jetMap φ N x U) (jetMap φ N x V) (d1 * D1) (d2 * D2)
      (jetMap φ N x A) (jetMap φ N x B) hG_map hH_map)

theorem poly_ramified_crt_root_split [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H d1 d2 Fpoly W Uinv m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hfW : Γ ⊢[PRAAx] polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) Fpoly W m ≐ jetZero q F N)
    (hinvW : Γ ⊢[PRAAx] polyModMul q F R S N (jetMul q F R S N G H) (d1 + d2)
      (polyCompMod q F R S N (jetMul q F R S N G H) (d1 + d2) (polyDeriv q F N Fpoly) W (monus m one))
      Uinv ≐ jetUnit q F R S N) :
    let W1 := polyMod q F R S N G d1 W
    let U1 := polyMod q F R S N G d1 Uinv
    let W2 := polyMod q F R S N H d2 W
    let U2 := polyMod q F R S N H d2 Uinv
    Γ ⊢[PRAAx] polyCompMod q F R S N G d1 Fpoly W1 m ≐ jetZero q F N ⋏
      polyModMul q F R S N G d1
        (polyCompMod q F R S N G d1 (polyDeriv q F N Fpoly) W1 (monus m one)) U1 ≐ jetUnit q F R S N ⋏
      polyCompMod q F R S N H d2 Fpoly W2 m ≐ jetZero q F N ⋏
      polyModMul q F R S N H d2
        (polyCompMod q F R S N H d2 (polyDeriv q F N Fpoly) W2 (monus m one)) U2 ≐ jetUnit q F R S N := by
  intro W1 U1 W2 U2
  have pos := le_trans Common.one_le_two hq
  let P_GH := jetMul q F R S N G H
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let dF := polyDeriv q F N Fpoly
  have hfW1 : Γ ⊢[PRAAx] polyCompMod q F R S N G d1 Fpoly W1 m ≐ jetZero q F N :=
    (poly_compMod_mod_arg q F R S N G d1 Fpoly W m hq hF hR hG).eqTrans
      (poly_crt_compMod_proj_left q F R S N G H d1 d2 Fpoly W m hq hF hR hG hH hd1 h2d hfW)
  have hfW2 : Γ ⊢[PRAAx] polyCompMod q F R S N H d2 Fpoly W2 m ≐ jetZero q F N :=
    (poly_compMod_mod_arg q F R S N H d2 Fpoly W m hq hF hR hH).eqTrans
      (poly_crt_compMod_proj_right q F R S N G H d1 d2 Fpoly W m hq hF hR hG hH hd2 h2d hfW)
  have hinvW1 : Γ ⊢[PRAAx] polyModMul q F R S N G d1
      (polyCompMod q F R S N G d1 dF W1 (monus m one)) U1 ≐ jetUnit q F R S N := by
    have hmod_L : Γ ⊢[PRAAx] polyCompMod q F R S N G d1 dF W1 (monus m one) ≐
        polyMod q F R S N G d1 (polyCompMod q F R S N P_GH (d1 + d2) dF W (monus m one)) :=
      (poly_compMod_mod_arg q F R S N G d1 dF W (monus m one) hq hF hR hG).eqTrans
        (poly_compMod_of_mul_factor q F R S N P_GH G H (d1 + d2) d1 d2 dF W (monus m one)
          hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqSymm
    exact (poly_modMul_congr q F R S N G d1 hmod_L (.eqRefl U1)).eqTrans
      ((poly_modMul_mod_left q F R S N G d1 _ U1 hq hF hR hG).eqTrans
        ((poly_modMul_mod_right q F R S N G d1 _ Uinv hq hF hR hG).eqTrans
          (poly_crt_unit_proj_left q F R S N G H d1 d2
            (polyCompMod q F R S N P_GH (d1 + d2) dF W (monus m one)) Uinv
            hq hF hR hG hH hd1 h2d hinvW)))
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] P_GH ≐ jetMul q F R S N H G := jet_mul_comm q F R S N G H pos hF
  have hinvW2 : Γ ⊢[PRAAx] polyModMul q F R S N H d2
      (polyCompMod q F R S N H d2 dF W2 (monus m one)) U2 ≐ jetUnit q F R S N := by
    have hmod_R : Γ ⊢[PRAAx] polyCompMod q F R S N H d2 dF W2 (monus m one) ≐
        polyMod q F R S N H d2 (polyCompMod q F R S N P_GH (d1 + d2) dF W (monus m one)) :=
      (poly_compMod_mod_arg q F R S N H d2 dF W (monus m one) hq hF hR hH).eqTrans
        (poly_compMod_of_mul_factor q F R S N P_GH H G (d1 + d2) d2 d1 dF W (monus m one)
          hq hF hR hP hH hG.andE₂.andE₁ hdeg hfac h2d).eqSymm
    exact (poly_modMul_congr q F R S N H d2 hmod_R (.eqRefl U2)).eqTrans
      ((poly_modMul_mod_left q F R S N H d2 _ U2 hq hF hR hH).eqTrans
        ((poly_modMul_mod_right q F R S N H d2 _ Uinv hq hF hR hH).eqTrans
          (poly_crt_unit_proj_right q F R S N G H d1 d2
            (polyCompMod q F R S N P_GH (d1 + d2) dF W (monus m one)) Uinv
            hq hF hR hG hH hd2 h2d hinvW)))
  exact .andI hfW1 (.andI hinvW1 (.andI hfW2 hinvW2))

theorem poly_ramified_crt_root_combine [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 Fpoly W1 U1 W2 U2 m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hfW1 : Γ ⊢[PRAAx] polyCompMod q F R S N G d1 Fpoly W1 m ≐ jetZero q F N)
    (hinvW1 : Γ ⊢[PRAAx] polyModMul q F R S N G d1
      (polyCompMod q F R S N G d1 (polyDeriv q F N Fpoly) W1 (monus m one)) U1 ≐ jetUnit q F R S N)
    (hfW2 : Γ ⊢[PRAAx] polyCompMod q F R S N H d2 Fpoly W2 m ≐ jetZero q F N)
    (hinvW2 : Γ ⊢[PRAAx] polyModMul q F R S N H d2
      (polyCompMod q F R S N H d2 (polyDeriv q F N Fpoly) W2 (monus m one)) U2 ≐ jetUnit q F R S N) :
    let W := polyCrt q F R S N G H U V d1 d2 W1 W2
    let Uinv := polyCrt q F R S N G H U V d1 d2 U1 U2
    let P_GH := jetMul q F R S N G H
    Γ ⊢[PRAAx] polyCompMod q F R S N P_GH (d1 + d2) Fpoly W m ≐ jetZero q F N ⋏
      polyModMul q F R S N P_GH (d1 + d2)
        (polyCompMod q F R S N P_GH (d1 + d2) (polyDeriv q F N Fpoly) W (monus m one)) Uinv ≐
        jetUnit q F R S N := by
  intro W Uinv P_GH
  have hfW := poly_crt_compMod_zero_of_components q F R S N G H U V d1 d2 Fpoly W1 W2 m
    hq hF hR hG hH hd1 hd2 h2d hU hV hBez hfW1 hfW2
  let dF := polyDeriv q F N Fpoly
  have hderiv := (poly_crt_compMod q F R S N G H U V d1 d2 dF W1 W2 (monus m one)
    hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm
  have hinv := (poly_modMul_congr q F R S N P_GH (d1 + d2) hderiv (.eqRefl Uinv)).eqTrans
    (poly_crt_unit_inv q F R S N G H U V d1 d2
      (polyCompMod q F R S N G d1 dF W1 (monus m one)) U1
      (polyCompMod q F R S N H d2 dF W2 (monus m one)) U2
      hq hF hR hG hH hd1 hd2 h2d hU hV hBez hinvW1 hinvW2)
  exact .andI hfW hinv

theorem poly_towerEmbed_crt_proj_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 W1 W2 a Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N G d1
        (polyTowerEmbed q F R S N (jetMul q F R S N G H) (d1 + d2)
          (polyCrt q F R S N G H U V d1 d2 W1 W2) a Q) ≐
      polyTowerEmbed q F R S N G d1 W1 a Q := by
  unfold polyTowerEmbed
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_compMod_of_mul_factor q F R S N (jetMul q F R S N G H) G H (d1 + d2) d1 d2 Q
      (polyCrt q F R S N G H U V d1 d2 W1 W2) a hq hF hR hP hG hH.andE₂.andE₁
      (.eqRefl (d1 + d2)) (.eqRefl _) h2d).eqTrans
    ((poly_compMod_mod_arg q F R S N G d1 Q _ a hq hF hR hG).eqSymm.eqTrans
      ((poly_compMod_congr q F R S N G d1 (.eqRefl Q)
        (poly_crt_mod_G q F R S N G H U V d1 d2 W1 W2 hq hF hR hG hH hd1 h2d hU hV hBez)
        (.eqRefl a)).eqTrans
        (poly_compMod_mod_arg q F R S N G d1 Q W1 a hq hF hR hG)))

theorem poly_towerEmbed_crt_proj_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 W1 W2 a Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N H d2
        (polyTowerEmbed q F R S N (jetMul q F R S N G H) (d1 + d2)
          (polyCrt q F R S N G H U V d1 d2 W1 W2) a Q) ≐
      polyTowerEmbed q F R S N H d2 W2 a Q := by
  unfold polyTowerEmbed
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    prtc_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have hdeg : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := by ipra_ring
  have hfac : Γ ⊢[PRAAx] jetMul q F R S N G H ≐ jetMul q F R S N H G :=
    jet_mul_comm q F R S N G H pos hF
  exact (poly_compMod_of_mul_factor q F R S N (jetMul q F R S N G H) H G (d1 + d2) d2 d1 Q
      (polyCrt q F R S N G H U V d1 d2 W1 W2) a hq hF hR hP hH hG.andE₂.andE₁
      hdeg hfac h2d).eqTrans
    ((poly_compMod_mod_arg q F R S N H d2 Q _ a hq hF hR hH).eqSymm.eqTrans
      ((poly_compMod_congr q F R S N H d2 (.eqRefl Q)
        (poly_crt_mod_H q F R S N G H U V d1 d2 W1 W2 hq hF hR hG hH hd2 h2d hU hV hBez)
        (.eqRefl a)).eqTrans
        (poly_compMod_mod_arg q F R S N H d2 Q W2 a hq hF hR hH)))

theorem poly_towerEmbed_crt [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 W1 W2 a Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N (jetMul q F R S N G H) (d1 + d2)
        (polyCrt q F R S N G H U V d1 d2 W1 W2) a Q ≐
      polyCrt q F R S N G H U V d1 d2
        (polyTowerEmbed q F R S N G d1 W1 a Q)
        (polyTowerEmbed q F R S N H d2 W2 a Q) := by
  unfold polyTowerEmbed
  exact (poly_crt_compMod q F R S N G H U V d1 d2 Q W1 W2 a
    hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm

end LeanProofs.IPRA.Algebra.FiniteSeries


