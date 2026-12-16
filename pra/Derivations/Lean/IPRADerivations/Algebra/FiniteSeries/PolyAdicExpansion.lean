import IPRADerivations.Algebra.FiniteSeries.PolyQuotientRing
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Polynomial-Adic (`G`-adic) Expansions and Ramified Tower Kernel Extraction

Constructive `G`-adic polynomial decomposition (`polyAdicState`, `polyAdicDigit`,
`polyAdicPrefix`), fundamental reconstruction and uniqueness theorems
(`poly_adic_reconstruct`, `poly_adic_mod_power`, `poly_adic_complete`,
`poly_adic_eval_unique`, `poly_adic_eval_digit`,
`poly_adic_digits_zero_of_mod_power_zero`), `jetMap` functoriality, ramified scalar
evaluation (`poly_eval_monic_power`, `poly_adic_eval_at_coeff`), tower kernel reduction
(`poly_tower_kernel_of_root_power`, `poly_tower_kernel_lift`), and linear factor
extraction (`poly_factor_of_root`), with zero `GRH` dependencies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic Helpers -/

omit [Coefficients] in
private theorem pa_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem pa_mul_zero (a : PTm n) :
    Γ ⊢[PRAAx] a * zero ≐ zero := by
  ipra_ring

omit [Coefficients] in
private theorem pa_mul_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  ipra_ring

omit [Coefficients] in
private theorem pa_mul_le_succ (a b : PTm n) :
    Γ ⊢[PRAAx] le (a * b) (a * succ b) :=
  le_congr (.eqRefl (a * b)) (pa_mul_succ_right a b).eqSymm (le_add_right (a * b) a)

omit [Coefficients] in
private theorem pa_monus_add_right (a b c : PTm n) (h : Γ ⊢[PRAAx] le (a + b) c) :
    Γ ⊢[PRAAx] a + monus c (a + b) ≐ monus c b := by
  have hb : Γ ⊢[PRAAx] le b c := le_trans (le_add_left b a) h
  have h1 := pa_add_monus b c hb
  have h2 := pa_add_monus (a + b) c h
  exact add_left_cancel
    ((by ipra_ring : Γ ⊢[PRAAx] b + (a + monus c (a + b)) ≐ (a + b) + monus c (a + b)).eqTrans
      (h2.eqTrans h1.eqSymm))

omit [Coefficients] in
private theorem pa_lt_mul_of_le_succ (d k N : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (d * succ k) N) :
    Γ ⊢[PRAAx] lt (d * k) N := by
  have h1 : Γ ⊢[PRAAx] le (d * k + one) (d * k + d) := Common.add_le_add (le_refl (d * k)) hd
  have hlt : Γ ⊢[PRAAx] lt (d * k) (d * succ k) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] d * k + one ≐ succ (d * k))
      (pa_mul_succ_right d k).eqSymm h1
  exact lt_of_lt_of_le hlt hk

/-! ## `PolyAdicAndTowerKernel` -/

/-- Packed parameter state for constructive `G`-adic Euclidean remainder iteration. -/
def polyAdicData (q F R S N G d A : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d A))
omit [Coefficients] in
ipra_subst polyAdicData

private def polyAdicStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  let dA := sndT (sndT (var 0))
  jetScale (fstT qF) (sndT qF) (fstT nG) one (sndT dA)

private def polyAdicStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dA := sndT (sndT (var 2))
  polyModQuot (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dA) (var 1)

/-- `k`-th remaining quotient state `Q_k` in the `G`-adic expansion of `A`. -/
def polyAdicState (q F R S N G d A k : PTm n) : PTm n :=
  ap2 (rec2 polyAdicStart polyAdicStep) k (polyAdicData q F R S N G d A)
omit [Coefficients] in
ipra_subst polyAdicState [subst_ap2, subst_polyAdicData]

theorem poly_adic_state_congr (q F R S N G d : PTm n) {A A' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] polyAdicState q F R S N G d A k ≐ polyAdicState q F R S N G d A' k' := by
  ipra_congr (polyAdicState (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hA, hk]

theorem poly_adic_state_zero (q F R S N G d A : PTm n) :
    Γ ⊢[PRAAx] polyAdicState q F R S N G d A zero ≐ jetScale q F N one A := by
  refine (rec2_zero polyAdicStart polyAdicStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyAdicStart (polyAdicData q F R S N G d A) ≐ _
  ipra_eval [inst1, polyAdicStart, polyAdicData, subst_jetScale]

theorem poly_adic_state_succ (q F R S N G d A k : PTm n) :
    Γ ⊢[PRAAx] polyAdicState q F R S N G d A (succ k) ≐
      polyModQuot q F R S N G d (polyAdicState q F R S N G d A k) := by
  refine (rec2_succ polyAdicStart polyAdicStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyAdicStep k (polyAdicState q F R S N G d A k)
    (polyAdicData q F R S N G d A) ≐ _
  ipra_eval [polyAdicStep, polyAdicData, subst_polyModQuot]

/-- `k`-th `G`-adic digit `C_k = Q_k mod G` of degree `< d`. -/
def polyAdicDigit (q F R S N G d A k : PTm n) : PTm n :=
  polyMod q F R S N G d (polyAdicState q F R S N G d A k)
omit [Coefficients] in
ipra_subst polyAdicDigit [subst_polyMod, subst_polyAdicState]

theorem poly_adic_digit_congr (q F R S N G d : PTm n) {A A' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] polyAdicDigit q F R S N G d A k ≐ polyAdicDigit q F R S N G d A' k' :=
  poly_mod_congr q F R S N G d (poly_adic_state_congr q F R S N G d hA hk)

theorem poly_adic_digit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyAdicDigit q F R S N G d A k) d ≐
      polyAdicDigit q F R S N G d A k :=
  poly_mod_trunc q F R S N G d (polyAdicState q F R S N G d A k) hq hF hR hG

private def polyAdicPrefStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyAdicPrefStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dA := sndT (sndT (var 2))
  jetAdd (fstT qF) (sndT qF) (fstT nG) (var 1)
    (jetMul (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG)
      (polyAdicDigit (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dA) (sndT dA) (var 0))
      (jetPower (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (var 0)))

/-- Constructive `k`-term `G`-adic partial expansion `∑_{j < k} C_j · G^j`. -/
def polyAdicPrefix (q F R S N G d A k : PTm n) : PTm n :=
  ap2 (rec2 polyAdicPrefStart polyAdicPrefStep) k (polyAdicData q F R S N G d A)
omit [Coefficients] in
ipra_subst polyAdicPrefix [subst_ap2, subst_polyAdicData]

theorem poly_adic_prefix_congr (q F R S N G d : PTm n) {A A' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A k ≐ polyAdicPrefix q F R S N G d A' k' := by
  ipra_congr (polyAdicPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hA, hk]

theorem poly_adic_prefix_zero (q F R S N G d A : PTm n) :
    Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A zero ≐ jetZero q F N := by
  refine (rec2_zero polyAdicPrefStart polyAdicPrefStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyAdicPrefStart (polyAdicData q F R S N G d A) ≐ _
  ipra_eval [inst1, polyAdicPrefStart, polyAdicData, subst_jetZero]

theorem poly_adic_prefix_succ (q F R S N G d A k : PTm n) :
    Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A (succ k) ≐
      jetAdd q F N (polyAdicPrefix q F R S N G d A k)
        (jetMul q F R S N (polyAdicDigit q F R S N G d A k) (jetPower q F R S N G k)) := by
  refine (rec2_succ polyAdicPrefStart polyAdicPrefStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyAdicPrefStep k (polyAdicPrefix q F R S N G d A k)
    (polyAdicData q F R S N G d A) ≐ _
  ipra_eval [polyAdicPrefStep, polyAdicData, subst_jetAdd, subst_jetMul, subst_polyAdicDigit, subst_jetPower]

/-- Fundamental `G`-adic decomposition invariant for all `d * k ≤ N`:
`jetScale one A ≐ state_k · G^k + prefix_k` with sharp degree truncations. -/
theorem poly_adic_reconstruct [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hk : Γ ⊢[PRAAx] le (d * k) N) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyAdicState q F R S N G d A k) (monus N (d * k)) ≐
        polyAdicState q F R S N G d A k ⋏
      polyTrunc q F N (polyAdicPrefix q F R S N G d A k) (d * k) ≐
        polyAdicPrefix q F R S N G d A k ⋏
      jetScale q F N one A ≐ jetAdd q F N
        (jetMul q F R S N (polyAdicState q F R S N G d A k) (jetPower q F R S N G k))
        (polyAdicPrefix q F R S N G d A k) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (d * k) N ⟶
      polyTrunc q F N (polyAdicState q F R S N G d A k) (monus N (d * k)) ≐
        polyAdicState q F R S N G d A k ⋏
      polyTrunc q F N (polyAdicPrefix q F R S N G d A k) (d * k) ≐
        polyAdicPrefix q F R S N G d A k ⋏
      jetScale q F N one A ≐ jetAdd q F N
        (jetMul q F R S N (polyAdicState q F R S N G d A k) (jetPower q F R S N G k))
        (polyAdicPrefix q F R S N G d A k) := by
    ipra_induct k using [subst_polyTrunc, subst_polyAdicState, subst_polyAdicPrefix,
      subst_jetAdd, subst_jetMul, subst_jetPower, subst_jetScale, PTm.subst_monus]
    · ipra_enter [_h0] with [pos, hq, hF, hR] using [subst_polyTrunc, subst_polyAdicState,
        subst_polyAdicPrefix, subst_jetAdd, subst_jetMul, subst_jetPower, subst_jetScale, PTm.subst_monus]
      have hs0 := poly_adic_state_zero (Γ := le (d * zero) N :: Γ) q F R S N G d A
      have hp0 := poly_adic_prefix_zero (Γ := le (d * zero) N :: Γ) q F R S N G d A
      have hdm0 : le (d * zero) N :: Γ ⊢[PRAAx] monus N (d * zero) ≐ N :=
        (congrMonus (.eqRefl N) (pa_mul_zero d)).eqTrans (monus_zero N)
      have hS0_t : _ ⊢[PRAAx] polyTrunc q F N (polyAdicState q F R S N G d A zero)
          (monus N (d * zero)) ≐ polyAdicState q F R S N G d A zero :=
        (poly_trunc_congr q F N hs0 hdm0).eqTrans
          ((poly_trunc_N_of_red q F N (jetScale q F N one A) pos
            (poly_scale_one_idemp q F N A pos)).eqTrans hs0.eqSymm)
      have hP0_t : _ ⊢[PRAAx] polyTrunc q F N (polyAdicPrefix q F R S N G d A zero)
          (d * zero) ≐ polyAdicPrefix q F R S N G d A zero :=
        (poly_trunc_congr q F N hp0 (pa_mul_zero d)).eqTrans
          ((poly_trunc_zero q F N zero pos).eqTrans hp0.eqSymm)
      have hA_eq : le (d * zero) N :: Γ ⊢[PRAAx] jetScale q F N one A ≐
          jetAdd q F N (jetMul q F R S N (polyAdicState q F R S N G d A zero)
            (jetPower q F R S N G zero)) (polyAdicPrefix q F R S N G d A zero) := by
        have hred := poly_scale_one_idemp q F N A pos
        have hmul := (jet_mul_congr q F R S N hs0 (jet_power_zero q F R S N G)).eqTrans
          (poly_mul_unit_of_red q F R S N (jetScale q F N one A) hq hF hR hred)
        exact ((poly_add_zero q F N (jetScale q F N one A) pos hred).eqSymm.eqTrans
          (jet_add_congr q F N hmul.eqSymm hp0.eqSymm))
      exact .andI hS0_t (.andI hP0_t hA_eq)
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyAdicState,
        subst_polyAdicPrefix, subst_jetAdd, subst_jetMul, subst_jetPower, subst_jetScale, PTm.subst_monus]
      ipra_enter [hk'] with [ih, pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyAdicState,
        subst_polyAdicPrefix, subst_jetAdd, subst_jetMul, subst_jetPower, subst_jetScale, PTm.subst_monus]
      ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, A]
      have hprev := ih.impE (le_trans (pa_mul_le_succ d' k') hk')
      let Sk := polyAdicState q' F' R' S' N' G' d' A' k'
      let Pk := polyAdicPrefix q' F' R' S' N' G' d' A' k'
      let S1 := polyAdicState q' F' R' S' N' G' d' A' (succ k')
      let P1 := polyAdicPrefix q' F' R' S' N' G' d' A' (succ k')
      let Dk := polyAdicDigit q' F' R' S' N' G' d' A' k'
      have hsuc_le : Δ ⊢[PRAAx] le (d' + d' * k') N' :=
        le_congr ((pa_mul_succ_right d' k').eqTrans (add_comm (d' * k') d')) (.eqRefl N') hk'
      have hm_eq : Δ ⊢[PRAAx] d' + monus N' (d' * succ k') ≐ monus N' (d' * k') :=
        (congrAdd (.eqRefl d') (congrMonus (.eqRefl N')
          ((pa_mul_succ_right d' k').eqTrans (add_comm (d' * k') d')))).eqTrans
          (pa_monus_add_right d' (d' * k') N' hsuc_le)
      have hSk_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' Sk (d' + monus N' (d' * succ k')) ≐ Sk :=
        (poly_trunc_congr q' F' N' (.eqRefl Sk) hm_eq).eqTrans hprev.andE₁
      have hS_next_le : Δ ⊢[PRAAx] le (d' + monus N' (d' * succ k')) N' :=
        le_congr hm_eq.eqSymm (.eqRefl N') (Common.monus_le_self N' (d' * k'))
      have hS1_eq : Δ ⊢[PRAAx] S1 ≐ polyModQuot q' F' R' S' N' G' d' Sk :=
        poly_adic_state_succ q' F' R' S' N' G' d' A' k'
      have hS1_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' S1 (monus N' (d' * succ k')) ≐ S1 := by
        have hqt := poly_modQuot_trunc_of_trunc q' F' R' S' N' G' d' Sk (monus N' (d' * succ k'))
          hq hF hR hG hSk_tr hS_next_le
        exact (poly_trunc_congr q' F' N' hS1_eq (.eqRefl (monus N' (d' * succ k')))).eqTrans
          (hqt.eqTrans hS1_eq.eqSymm)
      have hDk_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' Dk d' ≐ Dk :=
        poly_mod_trunc q' F' R' S' N' G' d' Sk hq hF hR hG
      have hGk_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' G' k') (succ (d' * k')) ≐
          jetPower q' F' R' S' N' G' k' :=
        poly_trunc_power_succ q' F' R' S' N' G' d' k' hq hF hR hG.andE₂.andE₁
      have hDG_tr : Δ ⊢[PRAAx] polyTrunc q' F' N'
          (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')) (d' * succ k') ≐
          jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k') :=
        (poly_trunc_congr q' F' N' (.eqRefl (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')))
          ((pa_mul_succ_right d' k').eqTrans (add_comm (d' * k') d'))).eqTrans
          (poly_trunc_mul_succ_right q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k') d' (d' * k') pos hDk_tr hGk_tr)
      have hP1_eq := poly_adic_prefix_succ (Γ := Δ) q' F' R' S' N' G' d' A' k'
      have hP1_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' P1 (d' * succ k') ≐ P1 := by
        have hPk_m := poly_trunc_mono q' F' N' Pk (d' * k') (d' * succ k') pos
          hprev.andE₂.andE₁ (pa_mul_le_succ d' k')
        exact (poly_trunc_congr q' F' N' hP1_eq (.eqRefl (d' * succ k'))).eqTrans
          ((poly_trunc_add q' F' N' Pk (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k'))
            (d' * succ k') pos hPk_m hDG_tr).eqTrans hP1_eq.eqSymm)
      have spSk := poly_mod_spec q' F' R' S' N' G' d' Sk hq hF hR hG
        (poly_red_of_trunc q' F' N' Sk (monus N' (d' * k')) pos hprev.andE₁)
      have hmul_step : Δ ⊢[PRAAx] jetMul q' F' R' S' N' Sk (jetPower q' F' R' S' N' G' k') ≐
          jetAdd q' F' N'
            (jetMul q' F' R' S' N' S1 (jetPower q' F' R' S' N' G' (succ k')))
            (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')) := by
        refine (jet_mul_congr q' F' R' S' N' (spSk.andE₂.andE₂.eqTrans
          (jet_add_congr q' F' N' (jet_mul_congr q' F' R' S' N' hS1_eq.eqSymm (.eqRefl G')) (.eqRefl Dk)))
          (.eqRefl (jetPower q' F' R' S' N' G' k'))).eqTrans ?_
        refine (jet_add_mul q' F' R' S' N' (jetMul q' F' R' S' N' S1 G') Dk (jetPower q' F' R' S' N' G' k') pos).eqTrans ?_
        exact jet_add_congr q' F' N'
          ((jet_mul_assoc q' F' R' S' N' S1 G' (jetPower q' F' R' S' N' G' k') hq hF hR).eqTrans
            (jet_mul_congr q' F' R' S' N' (.eqRefl S1)
              ((jet_mul_comm q' F' R' S' N' G' (jetPower q' F' R' S' N' G' k') pos hF).eqTrans
                (jet_power_succ q' F' R' S' N' G' k').eqSymm)))
          (.eqRefl (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')))
      have hA_next : Δ ⊢[PRAAx] jetScale q' F' N' one A' ≐
          jetAdd q' F' N' (jetMul q' F' R' S' N' S1 (jetPower q' F' R' S' N' G' (succ k'))) P1 := by
        refine hprev.andE₂.andE₂.eqTrans ?_
        refine (jet_add_congr q' F' N' hmul_step (.eqRefl Pk)).eqTrans ?_
        refine (jet_add_assoc q' F' N'
          (jetMul q' F' R' S' N' S1 (jetPower q' F' R' S' N' G' (succ k')))
          (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')) Pk pos).eqTrans ?_
        exact jet_add_congr q' F' N'
          (.eqRefl (jetMul q' F' R' S' N' S1 (jetPower q' F' R' S' N' G' (succ k'))))
          ((jet_add_comm q' F' N' (jetMul q' F' R' S' N' Dk (jetPower q' F' R' S' N' G' k')) Pk).eqTrans
            hP1_eq.eqSymm)
      exact .andI hS1_tr (.andI hP1_tr hA_next)
  exact himp.impE hk

/-- For `d * k < N`, the `k`-th `G`-adic state and prefix are literally `A / G^k` and `A mod G^k`. -/
theorem poly_adic_mod_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hk : Γ ⊢[PRAAx] lt (d * k) N) :
    Γ ⊢[PRAAx] polyModQuot q F R S N (jetPower q F R S N G k) (d * k) A ≐
        polyAdicState q F R S N G d A k ⋏
      polyMod q F R S N (jetPower q F R S N G k) (d * k) A ≐
        polyAdicPrefix q F R S N G d A k := by
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le (d * k)) hk
  have hGk := poly_monic_power q F R S N G d k hq hF hR hN0 hG hk
  have hrec := poly_adic_reconstruct q F R S N G d A k hq hF hR hG (le_of_lt hk)
  exact poly_mod_unique q F R S N (jetPower q F R S N G k)
    (polyAdicState q F R S N G d A k) (polyAdicPrefix q F R S N G d A k) (d * k) A
    hq hF hR hGk hrec.andE₁ hrec.andE₂.andE₁ hrec.andE₂.andE₂

/-- Completeness of `G`-adic expansion: if `polyTrunc A (d * k) ≐ A` (`d * k ≤ N`), then `state_k = 0` and `A = prefix_k`. -/
theorem poly_adic_complete [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hk : Γ ⊢[PRAAx] le (d * k) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d * k) ≐ A) :
    Γ ⊢[PRAAx] polyAdicState q F R S N G d A k ≐ jetZero q F N ⋏
      A ≐ polyAdicPrefix q F R S N G d A k := by
  have pos := le_trans Common.one_le_two hq
  have hred := poly_red_of_trunc q F N A (d * k) pos hA
  have hrec := poly_adic_reconstruct q F R S N G d A k hq hF hR hG hk
  ipra_cases (zero_or_succ (monus N (d * k))) as [hz, hs] with [pos, hq, hF, hR, hG, hk, hA, hred, hrec]
  · have hS_zero : _ ⊢[PRAAx] polyAdicState q F R S N G d A k ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N (polyAdicState q F R S N G d A k) pos
        ((poly_trunc_congr q F N (.eqRefl (polyAdicState q F R S N G d A k)) hz.eqSymm).eqTrans hrec.andE₁)
    have hmul0 : _ ⊢[PRAAx] jetMul q F R S N (polyAdicState q F R S N G d A k)
        (jetPower q F R S N G k) ≐ jetZero q F N :=
      (jet_mul_congr q F R S N hS_zero (.eqRefl (jetPower q F R S N G k))).eqTrans
        ((jet_mul_comm q F R S N (jetZero q F N) (jetPower q F R S N G k) pos hF).eqTrans
          (jet_mul_zero q F R S N (jetPower q F R S N G k)))
    have hP_red := poly_red_of_trunc q F N (polyAdicPrefix q F R S N G d A k) (d * k) pos hrec.andE₂.andE₁
    have hA_eq : _ ⊢[PRAAx] A ≐ polyAdicPrefix q F R S N G d A k :=
      hred.eqSymm.eqTrans (hrec.andE₂.andE₂.eqTrans
        ((jet_add_congr q F N hmul0 (.eqRefl (polyAdicPrefix q F R S N G d A k))).eqTrans
          (poly_zero_add q F N (polyAdicPrefix q F R S N G d A k) pos hP_red)))
    exact .andI hS_zero hA_eq
  · have h1m : _ ⊢[PRAAx] le one (monus N (d * k)) :=
      le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred (monus N (d * k))))
    have hdk_lt : _ ⊢[PRAAx] lt (d * k) N :=
      le_congr (by ipra_ring : _ ⊢[PRAAx] d * k + one ≐ succ (d * k))
        (pa_add_monus (d * k) N hk)
        (Common.add_le_add (le_refl (d * k)) h1m)
    have hmp := poly_adic_mod_power q F R S N G d A k hq hF hR hG hdk_lt
    have hN0 : _ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le (d * k)) hdk_lt
    have hGk := poly_monic_power q F R S N G d k hq hF hR hN0 hG hdk_lt
    have hu := poly_mod_unique q F R S N (jetPower q F R S N G k) (jetZero q F N) A (d * k) A
      hq hF hR hGk (poly_trunc_zero q F N (monus N (d * k)) pos) hA
      (hred.eqTrans ((poly_zero_add q F N A pos hred).eqSymm.eqTrans
        (jet_add_congr q F N ((jet_mul_comm q F R S N (jetZero q F N) (jetPower q F R S N G k) pos hF).eqTrans
          (jet_mul_zero q F R S N (jetPower q F R S N G k))).eqSymm (.eqRefl A))))
    exact .andI (hmp.andE₁.eqSymm.eqTrans hu.andE₁) (hu.andE₂.eqSymm.eqTrans hmp.andE₂)

/-! ### General `G`-adic Evaluation, Uniqueness, and Kernel Extraction -/

/-- Packed parameter data for evaluating a `G`-adic series `∑_{j < k} f(j, x) · G^j`. -/
def polyAdicEvalData (q F R S N G x : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) x)
omit [Coefficients] in
ipra_subst polyAdicEvalData

/-- Term body `f(j, x) · G^j` inside `polyAdicEval`. -/
def polyAdicEvalBody (f : PTm 2) : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let nG := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  jetMul (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG)
    (inst2 f (var 0) x)
    (jetPower (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (var 0))

/-- General constructive `G`-adic polynomial evaluation `∑_{j < k} f(j, x) · G^j`. -/
def polyAdicEval (f : PTm 2) (q F R S N G k x : PTm n) : PTm n :=
  jetSum (polyAdicEvalBody f) q F N k (polyAdicEvalData q F R S N G x)
omit [Coefficients] in
ipra_subst polyAdicEval [subst_jetSum, subst_polyAdicEvalData]

omit [Coefficients] in
private theorem pa_subst_up_shift {m k : ℕ} (σ : Fin m → PTm k) (t : PTm m) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

omit [Coefficients] in
private theorem pa_inst2_congr (f : PTm 2) {a a' x x' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst2 f a x ≐ inst2 f a' x' := by
  have hv : ∀ i : Fin 2, Γ ⊢[PRAAx] (![a, x] i) ≐ (![a', x'] i) := by
    intro i; match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hx
  exact Prf.eqCongr f hv

private theorem poly_adic_eval_body (f : PTm 2) (q F R S N G m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (polyAdicEvalBody f) m (polyAdicEvalData q F R S N G x) ≐
      jetMul q F R S N (inst2 f m x) (jetPower q F R S N G m) := by
  have hx_eq : Γ ⊢[PRAAx] sndT (sndT (polyAdicEvalData q F R S N G x)) ≐ x := by
    ipra_eval [polyAdicEvalData]
  have hf_eq : Γ ⊢[PRAAx]
      subst ![m, sndT (sndT (polyAdicEvalData q F R S N G x))] f ≐ inst2 f m x :=
    pa_inst2_congr f (.eqRefl m) hx_eq
  have h1 : Γ ⊢[PRAAx] inst2 (polyAdicEvalBody f) m (polyAdicEvalData q F R S N G x) ≐
      jetMul q F R S N
        (subst ![m, sndT (sndT (polyAdicEvalData q F R S N G x))] f)
        (jetPower q F R S N G m) := by
    ipra_eval [polyAdicEvalBody, polyAdicEvalData, subst_jetMul, subst_inst2, subst_jetPower]
  exact h1.eqTrans (jet_mul_congr q F R S N hf_eq (.eqRefl (jetPower q F R S N G m)))

theorem poly_adic_eval_congr (f : PTm 2) (q F R S N G : PTm n) {k k' x x' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] polyAdicEval f q F R S N G k x ≐ polyAdicEval f q F R S N G k' x' := by
  ipra_congr (polyAdicEval f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, hk, hx]

theorem poly_adic_eval_zero (f : PTm 2) (q F R S N G x : PTm n) :
    Γ ⊢[PRAAx] polyAdicEval f q F R S N G zero x ≐ jetZero q F N :=
  jet_sum_zero (polyAdicEvalBody f) q F N (polyAdicEvalData q F R S N G x)

theorem poly_adic_eval_succ (f : PTm 2) (q F R S N G k x : PTm n) :
    Γ ⊢[PRAAx] polyAdicEval f q F R S N G (succ k) x ≐
      jetAdd q F N (polyAdicEval f q F R S N G k x)
        (jetMul q F R S N (inst2 f k x) (jetPower q F R S N G k)) :=
  (jet_sum_succ (polyAdicEvalBody f) q F N k (polyAdicEvalData q F R S N G x)).eqTrans
    (jet_add_congr q F N (.eqRefl (polyAdicEval f q F R S N G k x))
      (poly_adic_eval_body f q F R S N G k x))

private theorem pa_all_trunc_at [ModularCoefficients] (f : PTm 2) (q F N d k x m : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐ inst2 f (var 0) (Syn.shift x)))
    (hm : Γ ⊢[PRAAx] lt m k) :
    Γ ⊢[PRAAx] polyTrunc q F N (inst2 f m x) d ≐ inst2 f m x := by
  ipra_elim hf at m with [hm] using [subst_polyTrunc, subst_inst2]

private theorem pa_all_trunc_restrict [ModularCoefficients] (f : PTm 2) (q F N d k x m : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐ inst2 f (var 0) (Syn.shift x)))
    (hm : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐ inst2 f (var 0) (Syn.shift x)) := by
  ipra_enter [hj] with [hm] using [subst_polyTrunc, subst_inst2]
  exact hf.allOpen.wk.impE (lt_of_lt_of_le hj hm)

theorem poly_adic_eval_trunc [ModularCoefficients] [UnitalCoefficients]
    (f : PTm 2) (q F R S N G d k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyTrunc q F N G (succ d) ≐ G)
    (hfd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐
        inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyAdicEval f q F R S N G k x) (d * k) ≐
      polyAdicEval f q F R S N G k x := by
  have pos := le_trans Common.one_le_two hq
  have hstep (m : PTm n) : Γ ⊢[PRAAx] le m k ⟶
      polyTrunc q F N (polyAdicEval f q F R S N G m x) (d * m) ≐
        polyAdicEval f q F R S N G m x := by
    ipra_induct m using [subst_polyTrunc, subst_polyAdicEval]
    · ipra_enter [_hm] with [pos] using [subst_polyTrunc, subst_polyAdicEval]
      exact (poly_trunc_congr q F N (poly_adic_eval_zero f q F R S N G x) (pa_mul_zero d)).eqTrans
        ((poly_trunc_zero q F N zero pos).eqTrans (poly_adic_eval_zero f q F R S N G x).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyAdicEval]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyAdicEval]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, k, x]
      have hprev_t := poly_trunc_mono q' F' N' (polyAdicEval f q' F' R' S' N' G' m' x')
        (d' * m') (d' * succ m') pos (ih.impE (le_trans (le_succ_self m') hm')) (pa_mul_le_succ d' m')
      have hfm_t : _ ⊢[PRAAx] polyTrunc q' F' N' (inst2 f m' x') d' ≐ inst2 f m' x' :=
        hfd.allOpen.wk.wk.impE hm'
      have hGk_t := poly_trunc_power_succ q' F' R' S' N' G' d' m' hq hF hR hG
      have hterm_t : _ ⊢[PRAAx] polyTrunc q' F' N'
          (jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m')) (d' * succ m') ≐
          jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m') :=
        (poly_trunc_congr q' F' N'
          (.eqRefl (jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m')))
          ((pa_mul_succ_right d' m').eqTrans (add_comm (d' * m') d'))).eqTrans
          (poly_trunc_mul_succ_right q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m')
            d' (d' * m') pos hfm_t hGk_t)
      have hsuc := poly_adic_eval_succ (Γ := Δ) f q' F' R' S' N' G' m' x'
      exact (poly_trunc_congr q' F' N' hsuc (.eqRefl (d' * succ m'))).eqTrans
        ((poly_trunc_add q' F' N' (polyAdicEval f q' F' R' S' N' G' m' x')
          (jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m'))
          (d' * succ m') pos hprev_t hterm_t).eqTrans hsuc.eqSymm)
  exact (hstep k).impE (le_refl k)

/-- Digit extraction slice for representing `polyAdicPrefix` as a `polyAdicEval`. -/
def polyAdicDigitSlice : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let nG := fstT (sndT (var 1))
  let dA := sndT (sndT (var 1))
  polyAdicDigit (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dA) (sndT dA) (var 0)

private theorem poly_adic_digit_slice_at (q F R S N G d A j : PTm n) :
    Γ ⊢[PRAAx] inst2 polyAdicDigitSlice j (polyAdicData q F R S N G d A) ≐
      polyAdicDigit q F R S N G d A j := by
  ipra_eval [polyAdicDigitSlice, polyAdicData, subst_polyAdicDigit]

theorem poly_adic_prefix_eq_eval (q F R S N G d A k : PTm n) :
    Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A k ≐
      polyAdicEval polyAdicDigitSlice q F R S N G k (polyAdicData q F R S N G d A) := by
  ipra_induct k using [subst_polyAdicPrefix, subst_polyAdicEval, subst_polyAdicData]
  · exact (poly_adic_prefix_zero q F R S N G d A).eqTrans
      (poly_adic_eval_zero polyAdicDigitSlice q F R S N G (polyAdicData q F R S N G d A)).eqSymm
  · ipra_step [ih] using [subst_polyAdicPrefix, subst_polyAdicEval, subst_polyAdicData]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, A]
    refine (poly_adic_prefix_succ q' F' R' S' N' G' d' A' k').eqTrans ?_
    refine (jet_add_congr q' F' N' ih (jet_mul_congr q' F' R' S' N'
      (poly_adic_digit_slice_at q' F' R' S' N' G' d' A' k').eqSymm (.eqRefl (jetPower q' F' R' S' N' G' k')))).eqTrans ?_
    exact (poly_adic_eval_succ polyAdicDigitSlice q' F' R' S' N' G' k' (polyAdicData q' F' R' S' N' G' d' A')).eqSymm

private theorem poly_adic_eval_unique_back [ModularCoefficients] [UnitalCoefficients]
    (f g : PTm 2) (q F R S N G d k x y t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le (d * k) N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐
        inst2 f (var 0) (Syn.shift x)))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 g (var 0) (Syn.shift y)) (Syn.shift d) ≐
        inst2 g (var 0) (Syn.shift y)))
    (hEq : Γ ⊢[PRAAx] polyAdicEval f q F R S N G k x ≐ polyAdicEval g q F R S N G k y)
    (ht : Γ ⊢[PRAAx] le t k) :
    Γ ⊢[PRAAx] polyAdicEval f q F R S N G (monus k t) x ≐
      polyAdicEval g q F R S N G (monus k t) y := by
  have himp : Γ ⊢[PRAAx] le t k ⟶
      polyAdicEval f q F R S N G (monus k t) x ≐ polyAdicEval g q F R S N G (monus k t) y := by
    ipra_induct t using [subst_polyAdicEval, PTm.subst_monus]
    · ipra_enter [_ht] with [hEq] using [subst_polyAdicEval, PTm.subst_monus]
      exact (poly_adic_eval_congr f q F R S N G (monus_zero k) (.eqRefl x)).eqTrans
        (hEq.eqTrans (poly_adic_eval_congr g q F R S N G (monus_zero k) (.eqRefl y)).eqSymm)
    · ipra_step [ih] with [hq, hF, hR, hG, hd, hk, hf, hg]
        using [subst_polyAdicEval, PTm.subst_monus, subst_polyTrunc, subst_inst2, pa_subst_up_shift]
      ipra_scope t' sh Δ shifting [q, F, R, S, N, G, d, k, x, y]
      ipra_enter [ht'] with [ih, hq, hF, hR, hG, hd, hk, hf, hg]
        using [subst_polyAdicEval, PTm.subst_monus, subst_polyTrunc, subst_inst2, pa_subst_up_shift]
      let m := monus k' (succ t')
      have hmsuc : _ ⊢[PRAAx] monus k' t' ≐ succ m := Common.monus_succ_of_lt ht'
      have hprev : _ ⊢[PRAAx] polyAdicEval f q' F' R' S' N' G' (succ m) x' ≐
          polyAdicEval g q' F' R' S' N' G' (succ m) y' :=
        (poly_adic_eval_congr f q' F' R' S' N' G' hmsuc.eqSymm (.eqRefl x')).eqTrans
          ((ih.impE (le_trans (le_succ_self t') ht')).eqTrans
            (poly_adic_eval_congr g q' F' R' S' N' G' hmsuc (.eqRefl y')))
      have hsm_le : _ ⊢[PRAAx] le (succ m) k' :=
        le_congr hmsuc (.eqRefl k') (Common.monus_le_self k' t')
      have hm_le : _ ⊢[PRAAx] le m k' := le_trans (le_succ_self m) hsm_le
      have hdm1_le : _ ⊢[PRAAx] le (d' * succ m) N' :=
        le_trans (Common.mul_le_mul (le_refl d') hsm_le) hk
      have hdk_lt : _ ⊢[PRAAx] lt (d' * m) N' := pa_lt_mul_of_le_succ d' m N' hd hdm1_le
      have hN0 : _ ⊢[PRAAx] lt zero N' := lt_of_le_of_lt (zero_le (d' * m)) hdk_lt
      have hGk := poly_monic_power q' F' R' S' N' G' d' m hq hF hR hN0 hG hdk_lt
      have hfm_t := pa_all_trunc_at f q' F' N' d' k' x' m hf hsm_le
      have hgm_t := pa_all_trunc_at g q' F' N' d' k' y' m hg hsm_le
      have hf_prev := pa_all_trunc_restrict f q' F' N' d' k' x' m hf hm_le
      have hg_prev := pa_all_trunc_restrict g q' F' N' d' k' y' m hg hm_le
      have hEf_t := poly_adic_eval_trunc f q' F' R' S' N' G' d' m x' hq hF hR hG.andE₂.andE₁ hf_prev
      have hEg_t := poly_adic_eval_trunc g q' F' R' S' N' G' d' m y' hq hF hR hG.andE₂.andE₁ hg_prev
      have hsum_N : _ ⊢[PRAAx] le (d' + d' * m) N' :=
        le_congr ((pa_mul_succ_right d' m).eqTrans (add_comm (d' * m) d')) (.eqRefl N') hdm1_le
      have hdiv := poly_div_unique q' F' R' S' N' (jetPower q' F' R' S' N' G' m)
        (inst2 f m x') (polyAdicEval f q' F' R' S' N' G' m x')
        (inst2 g m y') (polyAdicEval g q' F' R' S' N' G' m y')
        d' (d' * m) hq hF hR hGk hfm_t hgm_t hEf_t hEg_t hsum_N
        (((jet_add_comm q' F' N'
            (jetMul q' F' R' S' N' (inst2 f m x') (jetPower q' F' R' S' N' G' m))
            (polyAdicEval f q' F' R' S' N' G' m x')).eqTrans
          (poly_adic_eval_succ f q' F' R' S' N' G' m x').eqSymm).eqTrans
          (hprev.eqTrans ((poly_adic_eval_succ g q' F' R' S' N' G' m y').eqTrans
            (jet_add_comm q' F' N' (polyAdicEval g q' F' R' S' N' G' m y')
              (jetMul q' F' R' S' N' (inst2 g m y') (jetPower q' F' R' S' N' G' m))))))
      exact hdiv.andE₂
  exact himp.impE ht

/-- Uniqueness of `G`-adic expansion (`∑_{j < k} D_j · G^j = ∑_{j < k} E_j · G^j` with `deg < d`, `1 ≤ d`, `d * k ≤ N`). -/
theorem poly_adic_eval_unique [ModularCoefficients] [UnitalCoefficients]
    (f g : PTm 2) (q F R S N G d k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le (d * k) N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐
        inst2 f (var 0) (Syn.shift x)))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 g (var 0) (Syn.shift y)) (Syn.shift d) ≐
        inst2 g (var 0) (Syn.shift y)))
    (hEq : Γ ⊢[PRAAx] polyAdicEval f q F R S N G k x ≐ polyAdicEval g q F R S N G k y) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)) := by
  ipra_enter [hj] with [hq, hF, hR, hG, hd, hk, hf, hg, hEq]
    using [subst_inst2, subst_polyAdicEval, subst_polyTrunc, pa_subst_up_shift]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, k, x, y]
  have hback := poly_adic_eval_unique_back f g q' F' R' S' N' G' d' k' x' y' (monus k' (succ j))
    hq hF hR hG hd hk hf hg hEq (Common.monus_le_self k' (succ j))
  have hmk := Common.monus_monus_of_le hj
  have hsuc_eq : _ ⊢[PRAAx] polyAdicEval f q' F' R' S' N' G' (succ j) x' ≐
      polyAdicEval g q' F' R' S' N' G' (succ j) y' :=
    (poly_adic_eval_congr f q' F' R' S' N' G' hmk.eqSymm (.eqRefl x')).eqTrans
      (hback.eqTrans (poly_adic_eval_congr g q' F' R' S' N' G' hmk (.eqRefl y')))
  have hj_le : _ ⊢[PRAAx] le j k' := le_trans (le_succ_self j) hj
  have hdm1_le : _ ⊢[PRAAx] le (d' * succ j) N' :=
    le_trans (Common.mul_le_mul (le_refl d') hj) hk
  have hdk_lt : _ ⊢[PRAAx] lt (d' * j) N' := pa_lt_mul_of_le_succ d' j N' hd hdm1_le
  have hN0 : _ ⊢[PRAAx] lt zero N' := lt_of_le_of_lt (zero_le (d' * j)) hdk_lt
  have hGk := poly_monic_power q' F' R' S' N' G' d' j hq hF hR hN0 hG hdk_lt
  have hfj_t := pa_all_trunc_at f q' F' N' d' k' x' j hf hj
  have hgj_t := pa_all_trunc_at g q' F' N' d' k' y' j hg hj
  have hf_prev := pa_all_trunc_restrict f q' F' N' d' k' x' j hf hj_le
  have hg_prev := pa_all_trunc_restrict g q' F' N' d' k' y' j hg hj_le
  have hEf_t := poly_adic_eval_trunc f q' F' R' S' N' G' d' j x' hq hF hR hG.andE₂.andE₁ hf_prev
  have hEg_t := poly_adic_eval_trunc g q' F' R' S' N' G' d' j y' hq hF hR hG.andE₂.andE₁ hg_prev
  have hsum_N : _ ⊢[PRAAx] le (d' + d' * j) N' :=
    le_congr ((pa_mul_succ_right d' j).eqTrans (add_comm (d' * j) d')) (.eqRefl N') hdm1_le
  exact (poly_div_unique q' F' R' S' N' (jetPower q' F' R' S' N' G' j)
    (inst2 f j x') (polyAdicEval f q' F' R' S' N' G' j x')
    (inst2 g j y') (polyAdicEval g q' F' R' S' N' G' j y')
    d' (d' * j) hq hF hR hGk hfj_t hgj_t hEf_t hEg_t hsum_N
    (((jet_add_comm q' F' N'
        (jetMul q' F' R' S' N' (inst2 f j x') (jetPower q' F' R' S' N' G' j))
        (polyAdicEval f q' F' R' S' N' G' j x')).eqTrans
      (poly_adic_eval_succ f q' F' R' S' N' G' j x').eqSymm).eqTrans
      (hsuc_eq.eqTrans ((poly_adic_eval_succ g q' F' R' S' N' G' j y').eqTrans
        (jet_add_comm q' F' N' (polyAdicEval g q' F' R' S' N' G' j y')
          (jetMul q' F' R' S' N' (inst2 g j y') (jetPower q' F' R' S' N' G' j))))))).andE₁

/-- Extracting the `j`-th `G`-adic digit of a constructive `G`-adic polynomial recovers `f(j, x)` for all `j < k`. -/
theorem poly_adic_eval_digit [ModularCoefficients] [UnitalCoefficients]
    (f : PTm 2) (q F R S N G d k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le (d * k) N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐
        inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyAdicDigit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d)
        (Syn.shift (polyAdicEval f q F R S N G k x)) (var 0) ≐
        inst2 f (var 0) (Syn.shift x)) := by
  let A := polyAdicEval f q F R S N G k x
  have hA_tr := poly_adic_eval_trunc f q F R S N G d k x hq hF hR hG.andE₂.andE₁ hf
  have hcomp := (poly_adic_complete q F R S N G d A k hq hF hR hG hk hA_tr).andE₂
  have hpeq := hcomp.eqTrans (poly_adic_prefix_eq_eval q F R S N G d A k)
  have hdig_tr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 polyAdicDigitSlice (var 0) (Syn.shift (polyAdicData q F R S N G d A)))
        (Syn.shift d) ≐
        inst2 polyAdicDigitSlice (var 0) (Syn.shift (polyAdicData q F R S N G d A))) := by
    ipra_enter [_hj] with [hq, hF, hR, hG] using [subst_polyTrunc, subst_inst2, subst_polyAdicData]
    ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, A]
    have hds := poly_adic_digit_slice_at (Γ := Δ) q' F' R' S' N' G' d' A' j
    exact (poly_trunc_congr q' F' N' hds (.eqRefl d')).eqTrans
      ((poly_adic_digit_trunc q' F' R' S' N' G' d' A' j hq hF hR hG).eqTrans hds.eqSymm)
  have hu := poly_adic_eval_unique polyAdicDigitSlice f q F R S N G d k
    (polyAdicData q F R S N G d A) x hq hF hR hG hd hk hdig_tr hf hpeq.eqSymm
  ipra_enter [hj] using [subst_polyAdicDigit, subst_inst2]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, k, x]
  let A' := polyAdicEval f q' F' R' S' N' G' k' x'
  have hds := poly_adic_digit_slice_at (Γ := Δ) q' F' R' S' N' G' d' A' j
  have hinst : Δ ⊢[PRAAx]
      inst2 polyAdicDigitSlice j (polyAdicData q' F' R' S' N' G' d' A') ≐ inst2 f j x' := by
    simpa only [Δ, j, q', F', R', S', N', G', d', k', x', A', A, sh, Syn.shift,
      subst_polyAdicData, subst_polyAdicEval] using hu.allOpen.wk.impE hj
  exact hds.eqSymm.eqTrans hinst

theorem poly_adic_prefix_zero_of_digits_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyAdicDigit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (Syn.shift A) (var 0) ≐
        jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A k ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hstep (m : PTm n) : Γ ⊢[PRAAx] le m k ⟶
      polyAdicPrefix q F R S N G d A m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyAdicPrefix, subst_jetZero]
    · ipra_enter [_hm]
      exact poly_adic_prefix_zero q F R S N G d A
    · ipra_step [ih] with [pos, hF] using [subst_polyAdicPrefix, subst_jetZero]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A, k]
      ipra_enter [hm'] with [ih, pos, hF] using [subst_polyAdicPrefix, subst_jetZero]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hm_zero : _ ⊢[PRAAx] polyAdicDigit q' F' R' S' N' G' d' A' m' ≐ jetZero q' F' N' :=
        hz.allOpen.wk.wk.impE hm'
      refine (poly_adic_prefix_succ q' F' R' S' N' G' d' A' m').eqTrans ?_
      refine (jet_add_congr q' F' N' hprev
        ((jet_mul_congr q' F' R' S' N' hm_zero (.eqRefl (jetPower q' F' R' S' N' G' m'))).eqTrans
          ((jet_mul_comm q' F' R' S' N' (jetZero q' F' N') (jetPower q' F' R' S' N' G' m') pos hF).eqTrans
            (jet_mul_zero q' F' R' S' N' (jetPower q' F' R' S' N' G' m'))))).eqTrans ?_
      exact poly_zero_add q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')
  exact (hstep k).impE (le_refl k)

private def polyAdicZeroSlice : PTm 2 := var 1

omit [Coefficients] in
private theorem poly_adic_zero_slice_at (z j : PTm n) :
    Γ ⊢[PRAAx] inst2 polyAdicZeroSlice j z ≐ z := by
  ipra_eval [polyAdicZeroSlice]

private theorem poly_adic_eval_zero_slice [ModularCoefficients]
    (q F R S N G k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polyAdicEval polyAdicZeroSlice q F R S N G k (jetZero q F N) ≐ jetZero q F N := by
  ipra_induct k using [subst_polyAdicEval, subst_jetZero]
  · exact poly_adic_eval_zero polyAdicZeroSlice q F R S N G (jetZero q F N)
  · ipra_step [ih] with [hq, hF] using [subst_polyAdicEval, subst_jetZero]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G]
    refine (poly_adic_eval_succ polyAdicZeroSlice q' F' R' S' N' G' k' (jetZero q' F' N')).eqTrans ?_
    refine (jet_add_congr q' F' N' ih
      ((jet_mul_congr q' F' R' S' N' (poly_adic_zero_slice_at (jetZero q' F' N') k')
          (.eqRefl (jetPower q' F' R' S' N' G' k'))).eqTrans
        ((jet_mul_comm q' F' R' S' N' (jetZero q' F' N') (jetPower q' F' R' S' N' G' k') hq hF).eqTrans
          (jet_mul_zero q' F' R' S' N' (jetPower q' F' R' S' N' G' k'))))).eqTrans ?_
    exact poly_zero_add q' F' N' (jetZero q' F' N') hq (poly_zero_red q' F' N')

/-- `G^k ∣ A` (`polyMod (G^k) A = 0`) implies all bottom `k` `G`-adic digits of `A` vanish. -/
theorem poly_adic_digits_zero_of_mod_power_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] lt (d * k) N)
    (hz : Γ ⊢[PRAAx] polyMod q F R S N (jetPower q F R S N G k) (d * k) A ≐ jetZero q F N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyAdicDigit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (Syn.shift A) (var 0) ≐
        jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N)) := by
  have pos := le_trans Common.one_le_two hq
  have hpref0 : Γ ⊢[PRAAx] polyAdicPrefix q F R S N G d A k ≐ jetZero q F N :=
    (poly_adic_mod_power q F R S N G d A k hq hF hR hG hk).andE₂.eqSymm.eqTrans hz
  have hEq : Γ ⊢[PRAAx] polyAdicEval polyAdicDigitSlice q F R S N G k (polyAdicData q F R S N G d A) ≐
      polyAdicEval polyAdicZeroSlice q F R S N G k (jetZero q F N) :=
    (poly_adic_prefix_eq_eval q F R S N G d A k).eqSymm.eqTrans
      (hpref0.eqTrans (poly_adic_eval_zero_slice q F R S N G k pos hF).eqSymm)
  have hdig_tr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 polyAdicDigitSlice (var 0) (Syn.shift (polyAdicData q F R S N G d A)))
        (Syn.shift d) ≐
        inst2 polyAdicDigitSlice (var 0) (Syn.shift (polyAdicData q F R S N G d A))) := by
    ipra_enter [_hj] with [hq, hF, hR, hG] using [subst_polyTrunc, subst_inst2, subst_polyAdicData]
    ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, A]
    have hds := poly_adic_digit_slice_at (Γ := Δ) q' F' R' S' N' G' d' A' j
    exact (poly_trunc_congr q' F' N' hds (.eqRefl d')).eqTrans
      ((poly_adic_digit_trunc q' F' R' S' N' G' d' A' j hq hF hR hG).eqTrans hds.eqSymm)
  have hzero_tr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 polyAdicZeroSlice (var 0) (Syn.shift (jetZero q F N))) (Syn.shift d) ≐
        inst2 polyAdicZeroSlice (var 0) (Syn.shift (jetZero q F N))) := by
    ipra_enter [_hj] with [pos] using [subst_polyTrunc, subst_inst2, subst_jetZero]
    ipra_scope j sh Δ shifting [q, F, N, d]
    have hzs := poly_adic_zero_slice_at (Γ := Δ) (jetZero q' F' N') j
    exact (poly_trunc_congr q' F' N' hzs (.eqRefl d')).eqTrans
      ((poly_trunc_zero q' F' N' d' pos).eqTrans hzs.eqSymm)
  have hu := poly_adic_eval_unique polyAdicDigitSlice polyAdicZeroSlice q F R S N G d k
    (polyAdicData q F R S N G d A) (jetZero q F N) hq hF hR hG hd (le_of_lt hk) hdig_tr hzero_tr hEq
  ipra_enter [hj] using [subst_polyAdicDigit, subst_jetZero]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, A, k]
  have hds := poly_adic_digit_slice_at (Γ := Δ) q' F' R' S' N' G' d' A' j
  have hinst : Δ ⊢[PRAAx]
      inst2 polyAdicDigitSlice j (polyAdicData q' F' R' S' N' G' d' A') ≐
        inst2 polyAdicZeroSlice j (jetZero q' F' N') := by
    simpa only [Δ, j, q', F', R', S', N', G', d', A', k', sh, Syn.shift,
      subst_polyAdicData, subst_jetZero] using hu.allOpen.wk.impE hj
  exact hds.eqSymm.eqTrans (hinst.eqTrans (poly_adic_zero_slice_at (jetZero q' F' N') j))

theorem jet_map_polyAdicState [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyAdicState q₁ F₁ R₁ S₁ N G d A k) ≐
      polyAdicState q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A) k := by
  ipra_induct k using [subst_jetMap, subst_polyAdicState]
  · refine (jet_map_congr φ N x (poly_adic_state_zero q₁ F₁ R₁ S₁ N G d A)).eqTrans ?_
    exact (jet_map_scale_of_hom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N one A hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans
      (poly_adic_state_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A)).eqSymm
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using [subst_jetMap, subst_polyAdicState]
    ipra_scope k' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, A]
    refine (jet_map_congr φ N' x' (poly_adic_state_succ q₁' F₁' R₁' S₁' N' G' d' A' k')).eqTrans ?_
    refine (jet_map_polyModQuot φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d'
      (polyAdicState q₁' F₁' R₁' S₁' N' G' d' A' k') hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    exact (poly_modQuot_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' ih).eqTrans
      (poly_adic_state_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' A') k').eqSymm

theorem jet_map_polyAdicDigit [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyAdicDigit q₁ F₁ R₁ S₁ N G d A k) ≐
      polyAdicDigit q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A) k :=
  (jet_map_polyMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d
    (polyAdicState q₁ F₁ R₁ S₁ N G d A k) hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
    (poly_mod_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
      (jet_map_polyAdicState φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A k hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG))

theorem jet_map_polyAdicPrefix [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyAdicPrefix q₁ F₁ R₁ S₁ N G d A k) ≐
      polyAdicPrefix q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A) k := by
  ipra_induct k using [subst_jetMap, subst_polyAdicPrefix]
  · refine (jet_map_congr φ N x (poly_adic_prefix_zero q₁ F₁ R₁ S₁ N G d A)).eqTrans ?_
    exact (jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
      (poly_adic_prefix_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A)).eqSymm
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using [subst_jetMap, subst_polyAdicPrefix]
    ipra_scope k' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, A]
    refine (jet_map_congr φ N' x' (poly_adic_prefix_succ q₁' F₁' R₁' S₁' N' G' d' A' k')).eqTrans ?_
    refine (jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N'
      (polyAdicPrefix q₁' F₁' R₁' S₁' N' G' d' A' k')
      (jetMul q₁' F₁' R₁' S₁' N' (polyAdicDigit q₁' F₁' R₁' S₁' N' G' d' A' k')
        (jetPower q₁' F₁' R₁' S₁' N' G' k')) hφ).eqTrans ?_
    refine (jet_add_congr q₂' F₂' N' ih
      ((jet_map_mul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N'
        (polyAdicDigit q₁' F₁' R₁' S₁' N' G' d' A' k')
        (jetPower q₁' F₁' R₁' S₁' N' G' k') hφ).eqTrans
        (jet_mul_congr q₂' F₂' R₂' S₂' N'
          (jet_map_polyAdicDigit φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' A' k'
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)
          (jet_map_power φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' k' hφ)))).eqTrans ?_
    exact (poly_adic_prefix_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' A') k').eqSymm

/-! ### Ramified Evaluation and Tower Kernel Lifts -/

/-- Evaluation of monic powers: `(G^k)(X) = G(X)^k` whenever `d * k < N`. -/
theorem poly_eval_monic_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hk : Γ ⊢[PRAAx] lt (d * k) N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetPower q F R S N G k) ≐
      coeffPower q F R S (towerEval q F R S X N G) k := by
  have himp : Γ ⊢[PRAAx] lt (d * k) N ⟶
      towerEval q F R S X N (jetPower q F R S N G k) ≐
        coeffPower q F R S (towerEval q F R S X N G) k := by
    ipra_induct k using [subst_towerEval, subst_jetPower, subst_coeffPower]
    · ipra_enter [_h0] with [hq, hF, hR, hN] using [subst_towerEval, subst_jetPower, subst_coeffPower]
      exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
        (jet_power_zero q F R S N G)).eqTrans
        ((poly_eval_unit q F R S X N hq hF hR hN).eqTrans
          (coeff_power_zero q F R S (towerEval q F R S X N G)).eqSymm)
    · ipra_step [ih] with [hq, hF, hR, hN, hG] using [subst_towerEval, subst_jetPower, subst_coeffPower]
      ipra_scope k' sh Δ shifting [q, F, R, S, X, N, G, d]
      ipra_enter [hk'] with [ih, hq, hF, hR, hN, hG] using [subst_towerEval, subst_jetPower, subst_coeffPower]
      have hprev_lt : _ ⊢[PRAAx] lt (d' * k') N' := lt_of_le_of_lt (pa_mul_le_succ d' k') hk'
      have hprev := ih.impE hprev_lt
      have htr := poly_trunc_power_succ q' F' R' S' N' G' d' k' hq hF hR hG.andE₂.andE₁
      have hle_sum : _ ⊢[PRAAx] le (succ (d' * k') + d') N' :=
        le_congr (by ipra_ring : _ ⊢[PRAAx] succ (d' * succ k') ≐ succ (d' * k') + d')
          (.eqRefl N') hk'
      refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
        (jet_power_succ q' F' R' S' N' G' k')).eqTrans ?_
      refine (poly_eval_mul_monic_right q' F' R' S' X' N' (jetPower q' F' R' S' N' G' k') G'
        (succ (d' * k')) d' hq hF hR hG htr hle_sum).eqTrans ?_
      exact (mul_pair_congr q' F' R' S' hprev (.eqRefl (towerEval q' F' R' S' X' N' G'))).eqTrans
        (coeff_power_succ q' F' R' S' (towerEval q' F' R' S' X' N' G') k').eqSymm
  exact himp.impE hk

/-- Packed parameter data for scalar evaluation of a `G`-adic expansion at `X`. -/
def polyAdicEvalCoeffData (q F R S X N G x : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT X N) (pairT G x))
omit [Coefficients] in
ipra_subst polyAdicEvalCoeffData

/-- Term body `f(j, x)(X) · G(X)^j` inside `coeffSum`. -/
def polyAdicEvalCoeffBody (f : PTm 2) : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let xn := fstT (sndT (var 1))
  let gx := sndT (sndT (var 1))
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let X := fstT xn
  let N := sndT xn
  let G := fstT gx
  let x := sndT gx
  coeffMul q F R S
    (towerEval q F R S X N (inst2 f (var 0) x))
    (coeffPower q F R S (towerEval q F R S X N G) (var 0))

private theorem poly_adic_eval_coeff_body (f : PTm 2) (q F R S X N G j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (polyAdicEvalCoeffBody f) j (polyAdicEvalCoeffData q F R S X N G x) ≐
      coeffMul q F R S
        (towerEval q F R S X N (inst2 f j x))
        (coeffPower q F R S (towerEval q F R S X N G) j) := by
  have hx_eq : Γ ⊢[PRAAx] sndT (sndT (sndT (polyAdicEvalCoeffData q F R S X N G x))) ≐ x := by
    ipra_eval [polyAdicEvalData, polyAdicEvalCoeffData]
  have hf_eq : Γ ⊢[PRAAx]
      subst ![j, sndT (sndT (sndT (polyAdicEvalCoeffData q F R S X N G x)))] f ≐ inst2 f j x :=
    pa_inst2_congr f (.eqRefl j) hx_eq
  have h1 : Γ ⊢[PRAAx] inst2 (polyAdicEvalCoeffBody f) j (polyAdicEvalCoeffData q F R S X N G x) ≐
      coeffMul q F R S
        (towerEval q F R S X N
          (subst ![j, sndT (sndT (sndT (polyAdicEvalCoeffData q F R S X N G x)))] f))
        (coeffPower q F R S (towerEval q F R S X N G) j) := by
    ipra_eval [polyAdicEvalCoeffBody, polyAdicEvalCoeffData, subst_coeffMul, subst_towerEval,
      subst_inst2, subst_coeffPower]
  exact h1.eqTrans (mul_pair_congr q F R S
    (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hf_eq)
    (.eqRefl (coeffPower q F R S (towerEval q F R S X N G) j)))

/-- Evaluating a `G`-adic series `∑_{j < k} f(j, x) · G^j` at `X` yields `∑_{j < k} f(j, x)(X) · G(X)^j`. -/
theorem poly_adic_eval_at_coeff [ModularCoefficients] [UnitalCoefficients]
    (f : PTm 2) (q F R S X N G d k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le (d * k) N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐
        inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyAdicEval f q F R S N G k x) ≐
      coeffSum (polyAdicEvalCoeffBody f) q F k (polyAdicEvalCoeffData q F R S X N G x) := by
  have pos := le_trans Common.one_le_two hq
  have hstep (m : PTm n) : Γ ⊢[PRAAx] le m k ⟶
      towerEval q F R S X N (polyAdicEval f q F R S N G m x) ≐
        coeffSum (polyAdicEvalCoeffBody f) q F m (polyAdicEvalCoeffData q F R S X N G x) := by
    ipra_induct m using [subst_towerEval, subst_polyAdicEval, subst_coeffSum,
      subst_polyAdicEvalCoeffData]
    · ipra_enter [_hm] with [hq, hF, hR] using [subst_towerEval, subst_polyAdicEval, subst_coeffSum]
      exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
        (poly_adic_eval_zero f q F R S N G x)).eqTrans
        ((poly_eval_zero q F R S X N hq hF hR).eqTrans
          (coeff_sum_zero (polyAdicEvalCoeffBody f) q F (polyAdicEvalCoeffData q F R S X N G x)).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, hk] using [subst_towerEval, subst_polyAdicEval,
        subst_coeffSum, subst_polyAdicEvalCoeffData]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, hd, hk] using [subst_towerEval,
        subst_polyAdicEval, subst_coeffSum, subst_polyAdicEvalCoeffData]
      ipra_scope m' sh Δ shifting [q, F, R, S, X, N, G, d, k, x]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hdm1_le : _ ⊢[PRAAx] le (d' * succ m') N' := le_trans (Common.mul_le_mul (le_refl d') hm') hk
      have hdk_lt : _ ⊢[PRAAx] lt (d' * m') N' := pa_lt_mul_of_le_succ d' m' N' hd hdm1_le
      have hN0 : _ ⊢[PRAAx] lt zero N' := lt_of_le_of_lt (zero_le (d' * m')) hdk_lt
      have hGk := poly_monic_power q' F' R' S' N' G' d' m' hq hF hR hN0 hG hdk_lt
      have hfm_t : _ ⊢[PRAAx] polyTrunc q' F' N' (inst2 f m' x') d' ≐ inst2 f m' x' :=
        hf.allOpen.wk.wk.impE hm'
      have hsum_N : _ ⊢[PRAAx] le (d' + d' * m') N' :=
        le_congr ((pa_mul_succ_right d' m').eqTrans (add_comm (d' * m') d')) (.eqRefl N') hdm1_le
      have hev_term : Δ ⊢[PRAAx] towerEval q' F' R' S' X' N'
          (jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m')) ≐
          inst2 (polyAdicEvalCoeffBody f) m' (polyAdicEvalCoeffData q' F' R' S' X' N' G' x') := by
        refine (poly_eval_mul_monic_right q' F' R' S' X' N' (inst2 f m' x')
          (jetPower q' F' R' S' N' G' m') d' (d' * m') hq hF hR hGk hfm_t hsum_N).eqTrans ?_
        exact (mul_pair_congr q' F' R' S' (.eqRefl (towerEval q' F' R' S' X' N' (inst2 f m' x')))
          (poly_eval_monic_power q' F' R' S' X' N' G' d' m' hq hF hR hN0 hG hdk_lt)).eqTrans
          (poly_adic_eval_coeff_body (Γ := Δ) f q' F' R' S' X' N' G' m' x').eqSymm
      refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
        (poly_adic_eval_succ f q' F' R' S' N' G' m' x')).eqTrans ?_
      refine (tower_eval_add q' F' R' S' X' N' (polyAdicEval f q' F' R' S' N' G' m' x')
        (jetMul q' F' R' S' N' (inst2 f m' x') (jetPower q' F' R' S' N' G' m')) pos).eqTrans ?_
      exact (sum_congr q' F' hprev hev_term).eqTrans
        (coeff_sum_succ (polyAdicEvalCoeffBody f) q' F' m' (polyAdicEvalCoeffData q' F' R' S' X' N' G' x')).eqSymm
  exact (hstep k).impE (le_refl k)

/-- Nilpotent root tower kernel reduction: if `G(X)^k = 0` (`k ≤ m`), then evaluating `A`
(of truncation `d * m ≤ N`) at `X` collapses to its `k`-term `G`-adic prefix. -/
theorem poly_tower_kernel_of_root_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d A k m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hkm : Γ ⊢[PRAAx] le k m) (hmN : Γ ⊢[PRAAx] le (d * m) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d * m) ≐ A)
    (hroot : Γ ⊢[PRAAx] coeffPower q F R S (towerEval q F R S X N G) k ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N A ≐
      towerEval q F R S X N (polyAdicPrefix q F R S N G d A k) := by
  have pos := le_trans Common.one_le_two hq
  have hcomp := (poly_adic_complete q F R S N G d A m hq hF hR hG hmN hA).andE₂
  have hsplit_eq : Γ ⊢[PRAAx] m ≐ k + monus m k := (pa_add_monus k m hkm).eqSymm
  have hstep (t : PTm n) : Γ ⊢[PRAAx] le (d * (k + t)) N ⟶
      towerEval q F R S X N (polyAdicPrefix q F R S N G d A (k + t)) ≐
        towerEval q F R S X N (polyAdicPrefix q F R S N G d A k) := by
    ipra_induct t using [subst_towerEval, subst_polyAdicPrefix]
    · ipra_enter [_ht]
      exact tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
        (poly_adic_prefix_congr q F R S N G d (.eqRefl A) (by ipra_ring : _ ⊢[PRAAx] k + zero ≐ k))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, hroot] using [subst_towerEval, subst_polyAdicPrefix]
      ipra_scope t' sh Δ shifting [q, F, R, S, X, N, G, d, A, k]
      ipra_enter [ht'] with [ih, pos, hq, hF, hR, hG, hd, hroot] using [subst_towerEval, subst_polyAdicPrefix]
      have hmul := le_congr (congrMul (.eqRefl d') (add_succ k' t')) (.eqRefl N') ht'
      have hkt_le : _ ⊢[PRAAx] le (d' * (k' + t')) N' := le_trans (pa_mul_le_succ d' (k' + t')) hmul
      have hprev := ih.impE hkt_le
      have hkt_lt : _ ⊢[PRAAx] lt (d' * (k' + t')) N' := pa_lt_mul_of_le_succ d' (k' + t') N' hd hmul
      have hN0 : _ ⊢[PRAAx] lt zero N' := lt_of_le_of_lt (zero_le (d' * (k' + t'))) hkt_lt
      have hGkt := poly_monic_power q' F' R' S' N' G' d' (k' + t') hq hF hR hN0 hG hkt_lt
      have hD_tr := poly_adic_digit_trunc q' F' R' S' N' G' d' A' (k' + t') hq hF hR hG
      have hsum_N : _ ⊢[PRAAx] le (d' + d' * (k' + t')) N' :=
        le_congr ((pa_mul_succ_right d' (k' + t')).eqTrans (add_comm (d' * (k' + t')) d'))
          (.eqRefl N') hmul
      have hpow_zero : _ ⊢[PRAAx] coeffPower q' F' R' S' (towerEval q' F' R' S' X' N' G') (k' + t') ≐
          coeffZero q' F' :=
        (coeff_power_add q' F' R' S' (towerEval q' F' R' S' X' N' G') k' t' hq hF hR).eqTrans
          ((mul_pair_congr q' F' R' S' hroot
              (.eqRefl (coeffPower q' F' R' S' (towerEval q' F' R' S' X' N' G') t'))).eqTrans
            (empty_left_product q' F' R' S'
              (coeffPower q' F' R' S' (towerEval q' F' R' S' X' N' G') t')))
      have hterm0 : _ ⊢[PRAAx] towerEval q' F' R' S' X' N'
          (jetMul q' F' R' S' N' (polyAdicDigit q' F' R' S' N' G' d' A' (k' + t'))
            (jetPower q' F' R' S' N' G' (k' + t'))) ≐ coeffZero q' F' :=
        (poly_eval_mul_monic_right q' F' R' S' X' N'
          (polyAdicDigit q' F' R' S' N' G' d' A' (k' + t')) (jetPower q' F' R' S' N' G' (k' + t'))
          d' (d' * (k' + t')) hq hF hR hGkt hD_tr hsum_N).eqTrans
          ((mul_pair_congr q' F' R' S'
              (.eqRefl (towerEval q' F' R' S' X' N' (polyAdicDigit q' F' R' S' N' G' d' A' (k' + t'))))
              ((poly_eval_monic_power q' F' R' S' X' N' G' d' (k' + t') hq hF hR hN0 hG hkt_lt).eqTrans
                hpow_zero)).eqTrans
            (empty_product q' F' R' S'
              (towerEval q' F' R' S' X' N' (polyAdicDigit q' F' R' S' N' G' d' A' (k' + t')))))
      have hadd0 : _ ⊢[PRAAx] coeffAdd q' F'
          (towerEval q' F' R' S' X' N' (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t')))
          (coeffZero q' F') ≐
          towerEval q' F' R' S' X' N' (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t')) :=
        (add_comm_vec q' F'
          (towerEval q' F' R' S' X' N' (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t')))
          (coeffZero q' F')).eqTrans
          (poly_eval_zero_add q' F' R' S' X' N'
            (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t')) hq hF hR)
      refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
        (poly_adic_prefix_congr q' F' R' S' N' G' d' (.eqRefl A') (add_succ k' t'))).eqTrans ?_
      refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
        (poly_adic_prefix_succ q' F' R' S' N' G' d' A' (k' + t'))).eqTrans ?_
      refine (tower_eval_add q' F' R' S' X' N' (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t'))
        (jetMul q' F' R' S' N' (polyAdicDigit q' F' R' S' N' G' d' A' (k' + t'))
          (jetPower q' F' R' S' N' G' (k' + t'))) pos).eqTrans ?_
      exact ((sum_congr q' F'
          (.eqRefl (towerEval q' F' R' S' X' N' (polyAdicPrefix q' F' R' S' N' G' d' A' (k' + t'))))
          hterm0).eqTrans hadd0).eqTrans hprev
  have hm_le : Γ ⊢[PRAAx] le (d * (k + monus m k)) N :=
    le_congr (congrMul (.eqRefl d) hsplit_eq) (.eqRefl N) hmN
  have hs := (hstep (monus m k)).impE hm_le
  exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
    (hcomp.eqTrans (poly_adic_prefix_congr q F R S N G d (.eqRefl A) hsplit_eq))).eqTrans hs

/-- Ramified tower kernel lift: if `G(X) = z · W` with nilpotent `z^k = 0` (`k ≤ m`), then
evaluating `A` (`polyTrunc A (d * m) = A`) at `X` lifts cleanly from its `k`-term `G`-adic prefix. -/
theorem poly_tower_kernel_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d A z W k m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hkm : Γ ⊢[PRAAx] le k m) (hmN : Γ ⊢[PRAAx] le (d * m) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d * m) ≐ A)
    (hfac : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffMul q F R S z W)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N A ≐
      towerEval q F R S X N (polyAdicPrefix q F R S N G d A k) := by
  have pos := le_trans Common.one_le_two hq
  have hGk_0 : Γ ⊢[PRAAx] coeffPower q F R S (towerEval q F R S X N G) k ≐ coeffZero q F := by
    have hpow_mul (j : PTm n) : Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S z W) j ≐
        coeffMul q F R S (coeffPower q F R S z j) (coeffPower q F R S W j) := by
      ipra_induct j using [subst_coeffPower, subst_coeffMul]
      · refine (coeff_power_zero q F R S (coeffMul q F R S z W)).eqTrans ?_
        exact ((unit_square q F R S hq hF hR).eqSymm.eqTrans
          (mul_pair_congr q F R S (coeff_power_zero q F R S z).eqSymm (coeff_power_zero q F R S W).eqSymm))
      · ipra_step [ih] with [pos, hq, hF, hR] using [subst_coeffPower, subst_coeffMul]
        ipra_scope j' sh Δ shifting [q, F, R, S, z, W]
        refine (coeff_power_succ q' F' R' S' (coeffMul q' F' R' S' z' W') j').eqTrans ?_
        refine (mul_pair_congr q' F' R' S' ih (.eqRefl (coeffMul q' F' R' S' z' W'))).eqTrans ?_
        refine (coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' z' j') (coeffPower q' F' R' S' W' j')
          (coeffMul q' F' R' S' z' W') hq hF hR).eqTrans ?_
        refine (mul_pair_congr q' F' R' S' (.eqRefl (coeffPower q' F' R' S' z' j'))
          ((coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' W' j') z' W' hq hF hR).eqSymm.eqTrans
            ((mul_pair_congr q' F' R' S'
                (coeff_mul_comm q' F' R' S' (coeffPower q' F' R' S' W' j') z' pos hF) (.eqRefl W')).eqTrans
              (coeff_mul_assoc q' F' R' S' z' (coeffPower q' F' R' S' W' j') W' hq hF hR)))).eqTrans ?_
        refine (coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' z' j') z'
          (coeffMul q' F' R' S' (coeffPower q' F' R' S' W' j') W') hq hF hR).eqSymm.eqTrans ?_
        exact mul_pair_congr q' F' R' S' (coeff_power_succ q' F' R' S' z' j').eqSymm
          (coeff_power_succ q' F' R' S' W' j').eqSymm
    refine (coeff_power_congr q F R S hfac (.eqRefl k)).eqTrans ?_
    exact (hpow_mul k).eqTrans
      ((mul_pair_congr q F R S hz (.eqRefl (coeffPower q F R S W k))).eqTrans
        (empty_left_product q F R S (coeffPower q F R S W k)))
  exact poly_tower_kernel_of_root_power q F R S X N G d A k m hq hF hR hG hd hkm hmN hA hGk_0

/-- Linear factor extraction at any root `r`: if `P(r) = 0`, then `(X - r) ∣ P`. -/
theorem poly_factor_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N)
    (hP : Γ ⊢[PRAAx] jetScale q F N one P ≐ P)
    (hr : Γ ⊢[PRAAx] coeffScale q F one r ≐ r)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S r N P ≐ coeffZero q F) :
    Γ ⊢[PRAAx] polyMod q F R S N (polyLinear q F R S N r) one P ≐ jetZero q F N ⋏
      P ≐ jetMul q F R S N (polyModQuot q F R S N (polyLinear q F R S N r) one P)
        (polyLinear q F R S N r) := by
  have pos := le_trans Common.one_le_two hq
  have hL_mon : Γ ⊢[PRAAx] polyMonic q F R S N (polyLinear q F R S N r) one :=
    poly_linear_monic q F R S N r hq hF hR hN
  have hsum := pa_add_monus one N (le_of_lt hN)
  have hP_tr : Γ ⊢[PRAAx] polyTrunc q F N P (one + monus N one) ≐ P :=
    (poly_trunc_congr q F N (.eqRefl P) hsum).eqTrans (poly_trunc_N_of_red q F N P pos hP)
  have hrem0 : Γ ⊢[PRAAx] entry (polyMod q F R S N (polyLinear q F R S N r) one P) zero ≐ coeffZero q F :=
    (poly_eval_eq_rem_linear q F R S N P r (monus N one) hq hF hR hN
      (le_congr hsum.eqSymm (.eqRefl N) (le_refl N)) hP_tr hr).eqSymm.eqTrans hroot
  have hrem_tr : Γ ⊢[PRAAx] polyTrunc q F N (polyMod q F R S N (polyLinear q F R S N r) one P) one ≐
      polyMod q F R S N (polyLinear q F R S N r) one P :=
    poly_mod_trunc q F R S N (polyLinear q F R S N r) one P hq hF hR hL_mon
  have hmod0 : Γ ⊢[PRAAx] polyMod q F R S N (polyLinear q F R S N r) one P ≐ jetZero q F N := by
    refine poly_eq_of_entries q F N (polyMod q F R S N (polyLinear q F R S N r) one P) (jetZero q F N)
      (poly_mod_red q F R S N (polyLinear q F R S N r) one P hq hF hR hL_mon) (poly_zero_red q F N) ?_
    ipra_enter [hi] with [pos, hrem0, hrem_tr]
      using [subst_polyMod, subst_polyLinear, subst_jetZero, subst_polyTrunc]
    ipra_scope i sh Δ shifting [q, F, R, S, N, P, r]
    ipra_cases (zero_or_succ i) as [hz, hs] with [pos, hrem0, hrem_tr, hi]
    · exact (entry_congr (.eqRefl (polyMod q' F' R' S' N' (polyLinear q' F' R' S' N' r') one P')) hz).eqTrans
        (hrem0.eqTrans (jet_zero_at q' F' N' i hi).eqSymm)
    · have h1i : _ ⊢[PRAAx] le one i := le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred i))
      exact ((entry_congr hrem_tr.eqSymm (.eqRefl i)).eqTrans
        (poly_trunc_high q' F' N' (polyMod q' F' R' S' N' (polyLinear q' F' R' S' N' r') one P')
          one i pos hi h1i)).eqTrans (jet_zero_at q' F' N' i hi).eqSymm
  exact .andI hmod0 (poly_mod_zero_iff_div q F R S N (polyLinear q F R S N r) one P hq hF hR hL_mon hP hmod0)

end LeanProofs.IPRA.Algebra.FiniteSeries
