import IPRADerivations.Algebra.FiniteSeries.PolyDerivative

/-!
# Constructive Modular Polynomial Composition and Newton Step

Constructive modular polynomial composition `polyCompMod` inside `(R[T] / (T^N)) / (G)` over
`Coefficients`, `ModularCoefficients`, and `UnitalCoefficients`, together with ring-homomorphism
laws, first-order and second-order Taylor expansions with `polyDeriv`, quadratic Newton step,
scalar root evaluation, divisor projection, and `jetMap` naturality, with zero `GRH` dependencies.

## Main Definitions & Theorems
- **Section 1 (`polyCompMod`)**: `polyCompMod`, basic laws (`congr`, `zero`, `succ`, `trunc`, `red`,
  `mod_self`, `mod_arg`, `trunc_outer`, `stabilize`), linearity in `P` (`zero_poly`, `add`, `scale`,
  `act`, `neg`, `sub`), evaluation on monomials, constants, unit, and indeterminate
  (`poly_compMod_monomial_high`, `poly_compMod_monomial`, `poly_compMod_const`, `poly_compMod_unit`,
  `poly_compMod_indet`, `poly_modPow_indet`, `poly_compMod_at_indet`, `poly_compMod_self_zero`),
  and multiplicativity and power laws (`poly_compMod_mul_monomial`, `poly_compMod_mul`,
  `poly_compMod_mul_deg`, `poly_compMod_power`).
- **Section 2 (Taylor Expansions & Newton Step)**: `polyCompModFirstQuot`,
  `polyCompModTaylorQuot`, first-order and second-order Taylor expansions
  (`poly_compMod_add_first`, `poly_compMod_firstQuot_taylor`, `poly_compMod_taylor`,
  `poly_compMod_taylor_trunc`), and quadratic Newton residual contraction (`poly_compMod_newton_step`).
- **Section 3 (Evaluation, Factor Projection & `jetMap`)**: `poly_eval_compMod_of_root`,
  `poly_compMod_of_mul_factor`, `jet_map_polyCompMod`, `jet_map_polyCompModFirstQuot`, and
  `jet_map_polyCompModTaylorQuot`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Private Helpers -/

omit [Coefficients] in
private theorem pc_le_antisymm (a b : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_cases (lt_or_eq_of_le h1) as [hlt, heq] with [h2]
  · exact le_lt_absurd _ h2 hlt
  · exact heq

omit [Coefficients] in
private theorem pc_monus_succ_one (m : PTm n) :
    Γ ⊢[PRAAx] monus (succ m) one ≐ m :=
  Common.monus_of_eq ((succ_add zero m).eqTrans (congrSucc (zero_add m))).eqSymm

omit [Coefficients] in
private theorem pc_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

private theorem pc_jet_add_interchange (q F N A B C D : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N A B) (jetAdd q F N C D) ≐
      jetAdd q F N (jetAdd q F N A C) (jetAdd q F N B D) :=
  (jet_add_assoc q F N A B (jetAdd q F N C D) pos).eqTrans
    ((jet_add_congr q F N (.eqRefl A)
      ((jet_add_assoc q F N B C D pos).eqSymm.eqTrans
        ((jet_add_congr q F N (jet_add_comm q F N B C) (.eqRefl D)).eqTrans
          (jet_add_assoc q F N C B D pos)))).eqTrans
      (jet_add_assoc q F N A C (jetAdd q F N B D) pos).eqSymm)

private theorem pc_jet_scale_zero_scalar [ModularCoefficients] (q F N A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N zero A pos) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [pos] using [subst_jetScale, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_at q' F' N' zero A' i hi).eqTrans
    ((coeff_scale_zero q' F' (entry A' i) pos).eqTrans (jet_zero_at q' F' N' i hi).eqSymm)

private theorem pc_jet_act_scale [ModularCoefficients] (q F R S N a c A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetAct q F R S N c (jetScale q F N a A) ≐
      jetAct q F R S N (coeffScale q F a c) A := by
  refine sequence_congr_bounded jetActBody jetActBody _ _ _ ?_
  ipra_enter [hi] with [pos, hF] using [subst_jetActData, subst_jetScale, subst_coeffScale]
  ipra_scope i sh Δ shifting [q, F, R, S, N, a, c, A]
  exact (jet_act_body q' F' R' S' c' (jetScale q' F' N' a' A') i).eqTrans
    ((mul_pair_congr q' F' R' S' (.eqRefl c') (jet_scale_at q' F' N' a' A' i hi)).eqTrans
      ((coeff_scalar_right q' F' R' S' a' c' (entry A' i) pos hF).eqTrans
        ((coeff_scalar_left q' F' R' S' a' c' (entry A' i) pos).eqSymm.eqTrans
          (jet_act_body q' F' R' S' (coeffScale q' F' a' c') A' i).eqSymm)))

private theorem pc_jet_act_scale_out [ModularCoefficients] (q F R S N a c A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F a c) A ≐
      jetScale q F N a (jetAct q F R S N c A) := by
  refine sequence_congr_bounded jetActBody jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [pos] using [subst_jetActData, subst_coeffScale, subst_jetScaleData, subst_jetAct]
  ipra_scope i sh Δ shifting [q, F, R, S, N, a, c, A]
  exact (jet_act_body q' F' R' S' (coeffScale q' F' a' c') A' i).eqTrans
    ((coeff_scalar_left q' F' R' S' a' c' (entry A' i) pos).eqTrans
      ((scalar_right_congr q' F' a' (jet_act_at q' F' R' S' N' c' A' i hi).eqSymm).eqTrans
        (jet_scale_body q' F' a' (jetAct q' F' R' S' N' c' A') i).eqSymm))

private theorem pc_jet_act_scale_one_coeff [ModularCoefficients] (q F R S N c A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F one c) A ≐ jetAct q F R S N c A :=
  (pc_jet_act_scale_out q F R S N one c A pos).eqTrans (poly_act_red q F R S N c A pos)

private theorem pc_poly_mod_add_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N (polyMod q F R S N G d A) B) ≐
      polyMod q F R S N G d (jetAdd q F N A B) :=
  (poly_mod_add q F R S N G d _ B hq hF hR hG).eqTrans
    ((jet_add_congr q F N (poly_mod_idemp q F R S N G d A hq hF hR hG)
      (.eqRefl (polyMod q F R S N G d B))).eqTrans
      (poly_mod_add q F R S N G d A B hq hF hR hG).eqSymm)

private theorem pc_poly_modMul_act_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetAct q F R S N z B) ≐
      jetAct q F R S N z (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (jetAct q F R S N z B) hq hF).eqTrans
    ((poly_modMul_act_left q F R S N G d z B A hq hF hR hG).eqTrans
      (jet_act_congr q F R S N (.eqRefl z) (poly_modMul_comm q F R S N G d B A hq hF)))

private theorem pc_poly_trunc_succ_split [ModularCoefficients] (q F N A k : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] polyTrunc q F N A (succ k) ≐
      jetAdd q F N (polyTrunc q F N A k) (polyMonomial q F N k (entry A k)) := by
  refine poly_eq_of_entries q F N _ _
    (poly_trunc_red q F N A (succ k) pos)
    (poly_add_red q F N _ _ pos (poly_trunc_red q F N A k pos)
      (poly_monomial_red q F N k (entry A k) pos)) ?_
  ipra_enter [hi] with [pos, hk] using
    [subst_polyTrunc, subst_jetAdd, subst_polyMonomial, subst_entry, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, A, k]
  ipra_cases (lt_or_le i k') as [hlo, hhi] with [pos, hk, hi]
  · have hsk := lt_of_lt_of_le hlo (le_succ_self k')
    have hL := poly_trunc_low q' F' N' A' (succ k') i hi hsk
    have hR := (jet_add_at q' F' N' _ _ i hi).eqTrans
      ((sum_congr q' F' (poly_trunc_low q' F' N' A' k' i hi hlo)
        (poly_monomial_miss q' F' N' k' (entry A' k') i pos hi (Common.ne_of_lt hlo))).eqTrans
        (coeff_add_zero_of_red q' F' _ pos (coeff_scale_one_scale q' F' one (entry A' i) pos)))
    exact hL.eqTrans hR.eqSymm
  · ipra_cases (lt_or_le i (succ k')) as [hsk, hge] with [pos, hk, hi, hhi]
    · refine .orE (Order.lt_succ_cases hsk) ?_ ?_
      · exact le_lt_absurd _ hhi.wk Prf.hyp0
      · refine (poly_trunc_low q' F' N' A' (succ k') i hi.wk hsk.wk).eqTrans ?_
        refine Prf.eqSymm ((jet_add_at q' F' N' (polyTrunc q' F' N' A' k')
            (polyMonomial q' F' N' k' (entry A' k')) i hi.wk).eqTrans ?_)
        refine (sum_congr q' F' (poly_trunc_high q' F' N' A' k' i pos.wk hi.wk hhi.wk) ?_).eqTrans
          (coeff_zero_add_of_red q' F' (coeffScale q' F' one (entry A' i)) pos.wk
            (coeff_scale_one_scale q' F' one (entry A' i) pos.wk))
        exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans
          ((poly_monomial_hit q' F' N' k' (entry A' k') hk.wk).eqTrans
            (scalar_right_congr q' F' one (entry_congr (.eqRefl A') Prf.hyp0.eqSymm)))
    · have hL := poly_trunc_high q' F' N' A' (succ k') i pos hi hge
      have hR := (jet_add_at q' F' N' _ _ i hi).eqTrans
        ((sum_congr q' F'
          (poly_trunc_high q' F' N' A' k' i pos hi (le_trans (le_succ_self k') hge))
          (poly_monomial_miss q' F' N' k' (entry A' k') i pos hi
            (Order.ne_symm (Common.ne_of_lt hge)))).eqTrans
          (empty_add_empty q' F'))
      exact hL.eqTrans hR.eqSymm

private theorem pc_modPow_two_eq_mul_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d H two ≐ polyModMul q F R S N G d H H := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ d) as [hd0, hds] with [pos, hq, hF, hR, hG]
  · have hL : _ ⊢[PRAAx] polyModPow q F R S N G d H two ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_modPow_trunc q F R S N G d H two hq hF hR hG))
    have hR' : _ ⊢[PRAAx] polyModMul q F R S N G d H H ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_modMul_trunc q F R S N G d H H hq hF hR hG))
    exact hL.eqTrans hR'.eqSymm
  · have hd1 : _ ⊢[PRAAx] le one d :=
      le_congr (.eqRefl one) hds.eqSymm (zero_lt_succ (pred d))
    exact (poly_modPow_succ q F R S N G d H one).eqTrans
      ((poly_modMul_congr q F R S N G d
        (poly_modPow_one q F R S N G d H hq hF hR hG hd1) (.eqRefl H)).eqTrans
        (poly_modMul_mod_left q F R S N G d H H hq hF hR hG))

private theorem pc_jet_map_act
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N c A : PTm n)
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetAct q₁ F₁ R₁ S₁ N c A) ≐
      jetAct q₂ F₂ R₂ S₂ N (inst2 φ c x) (jetMap φ N x A) := by
  refine sequence_congr_bounded (jetMapBody φ) jetActBody _ _ _ ?_
  ipra_enter [hi] with [hφ] using
    [subst_coeffHom, subst_jetMap, subst_jetAct, subst_jetActData, subst_pairT, subst_inst2]
  ipra_scope i sh Δ shifting [q1 := q₁, F1 := F₁, R1 := R₁, S1 := S₁,
    q2 := q₂, F2 := F₂, R2 := R₂, S2 := S₂, x1 := x, N1 := N, c1 := c, A1 := A]
  refine (jet_map_body φ x1 (jetAct q1 F1 R1 S1 N1 c1 A1) i).eqTrans ?_
  refine (congrInst2 φ (jet_act_at q1 F1 R1 S1 N1 c1 A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_mul φ q1 F1 R1 S1 q2 F2 R2 S2 x1 c1 (entry A1 i) hφ).eqTrans ?_
  exact (mul_pair_congr q2 F2 R2 S2 (.eqRefl (inst2 φ c1 x1))
    (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans
    (jet_act_body q2 F2 R2 S2 (inst2 φ c1 x1) (jetMap φ N1 x1 A1) i).eqSymm

/-! ## Section 1: Modular Polynomial Composition (`polyCompMod`) -/

def polyCompModData (q F R S N G d P A : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT P A)))
omit [Coefficients] in
ipra_subst polyCompModData

private def polyCompModBase : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyCompModStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dPA := sndT (sndT (var 2))
  let PA := sndT dPA
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dPA
  let P := fstT PA
  let A := sndT PA
  polyMod q F R S N G d
    (jetAdd q F N (var 1)
      (jetAct q F R S N (entry P (var 0)) (polyModPow q F R S N G d A (var 0))))

/-- Constructive evaluation `P(A) mod (G, T^N)` summing terms `0 ≤ i < m`. -/
def polyCompMod (q F R S N G d P A m : PTm n) : PTm n :=
  ap2 (rec2 polyCompModBase polyCompModStep) m (polyCompModData q F R S N G d P A)
omit [Coefficients] in
ipra_subst polyCompMod [subst_ap2, subst_polyCompModData]

theorem poly_compMod_congr (q F R S N G d : PTm n) {P P' A A' m m' : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ P') (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P A m ≐ polyCompMod q F R S N G d P' A' m' := by
  ipra_congr (polyCompMod (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hP, hA, hm]

theorem poly_compMod_zero (q F R S N G d P A : PTm n) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P A zero ≐ jetZero q F N := by
  refine (rec2_zero polyCompModBase polyCompModStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyCompModBase (polyCompModData q F R S N G d P A) ≐ _
  ipra_eval [inst1, polyCompModBase, polyCompModData, subst_jetZero]

theorem poly_compMod_succ (q F R S N G d P A m : PTm n) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P A (succ m) ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyCompMod q F R S N G d P A m)
          (jetAct q F R S N (entry P m) (polyModPow q F R S N G d A m))) := by
  refine (rec2_succ polyCompModBase polyCompModStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyCompModStep m (polyCompMod q F R S N G d P A m)
    (polyCompModData q F R S N G d P A) ≐ _
  ipra_eval [polyCompModStep, polyCompModData, subst_polyMod, subst_jetAdd,
    subst_jetAct, subst_entry, subst_polyModPow]

theorem poly_compMod_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCompMod q F R S N G d P A m) d ≐
      polyCompMod q F R S N G d P A m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_compMod_congr q F R S N G d (.eqRefl P) (.eqRefl A) hz).eqTrans
        (poly_compMod_zero q F R S N G d P A)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_compMod_congr q F R S N G d (.eqRefl P) (.eqRefl A) hz).eqTrans
        (poly_compMod_zero q F R S N G d P A)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_compMod_congr q F R S N G d (.eqRefl P) (.eqRefl A) hs).eqTrans
        (poly_compMod_succ q F R S N G d P A (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_compMod_congr q F R S N G d (.eqRefl P) (.eqRefl A) hs).eqTrans
        (poly_compMod_succ q F R S N G d P A (pred m))).eqSymm

theorem poly_compMod_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyCompMod q F R S N G d P A m) ≐
      polyCompMod q F R S N G d P A m :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_compMod_trunc q F R S N G d P A m hq hF hR hG)

theorem poly_compMod_mod_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polyCompMod q F R S N G d P A m) ≐
      polyCompMod q F R S N G d P A m :=
  poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
    (poly_compMod_trunc q F R S N G d P A m hq hF hR hG)

theorem poly_compMod_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (polyMod q F R S N G d A) m ≐
      polyCompMod q F R S N G d P A m := by
  ipra_induct m using [subst_polyCompMod, subst_polyMod]
  · exact (poly_compMod_zero q F R S N G d P _).eqTrans (poly_compMod_zero q F R S N G d P A).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG] using [subst_polyCompMod, subst_polyMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, A]
    refine (poly_compMod_succ q' F' R' S' N' G' d' P' _ m').eqTrans ?_
    exact (poly_mod_congr q' F' R' S' N' G' d'
      (jet_add_congr q' F' N' ih
        (jet_act_congr q' F' R' S' N' (.eqRefl (entry P' m'))
          (poly_modPow_mod_arg q' F' R' S' N' G' d' A' m' hq hF hR hG)))).eqTrans
      (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm

theorem poly_compMod_trunc_outer [ModularCoefficients]
    (q F R S N G d P k A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hm_k : Γ ⊢[PRAAx] le m k) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyTrunc q F N P k) A m ≐
      polyCompMod q F R S N G d P A m := by
  have himp : Γ ⊢[PRAAx] (le m k ⋏ le m N) ⟶
      polyCompMod q F R S N G d (polyTrunc q F N P k) A m ≐ polyCompMod q F R S N G d P A m := by
    ipra_induct m using [subst_polyCompMod, subst_polyTrunc]
    · ipra_enter [_h0] using [subst_polyCompMod, subst_polyTrunc]
      exact (poly_compMod_zero q F R S N G d _ A).eqTrans (poly_compMod_zero q F R S N G d P A).eqSymm
    · ipra_step [ih] with [hq] using [subst_polyCompMod, subst_polyTrunc]
      ipra_enter [hm] with [ih, hq] using [subst_polyCompMod, subst_polyTrunc]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, k, A]
      have hm_prev := ih.impE (.andI (le_trans (le_succ_self m') hm.andE₁)
        (le_trans (le_succ_self m') hm.andE₂))
      have hmk : Δ ⊢[PRAAx] lt m' k' := hm.andE₁
      have hmN' : Δ ⊢[PRAAx] lt m' N' := hm.andE₂
      have hcoeff : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry (polyTrunc q' F' N' P' k') m') (polyModPow q' F' R' S' N' G' d' A' m') ≐
          jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' A' m') :=
        (jet_act_congr q' F' R' S' N' (poly_trunc_low q' F' N' P' k' m' hmN' hmk) (.eqRefl _)).eqTrans
          (pc_jet_act_scale_one_coeff q' F' R' S' N' (entry P' m') _ hq)
      refine (poly_compMod_succ q' F' R' S' N' G' d' _ A' m').eqTrans ?_
      exact (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hm_prev hcoeff)).eqTrans
        (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm
  exact himp.impE (.andI hm_k hmN)

private theorem pc_compMod_zero_of_lt_vanish [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A k m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hm : Γ ⊢[PRAAx] le m k)
    (hv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      entry (Syn.shift P) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P A m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m k ⟶ polyCompMod q F R S N G d P A m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyCompMod, subst_jetZero]
    · ipra_enter [_h0] using [subst_polyCompMod, subst_jetZero]
      exact poly_compMod_zero q F R S N G d P A
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetZero]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetZero]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, A, k]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have he0 : Δ ⊢[PRAAx] entry P' m' ≐ coeffZero q' F' := hv.allOpen.wk2.impE hm'
      refine (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        ((jet_add_congr q' F' N' hprev
          ((jet_act_congr q' F' R' S' N' he0 (.eqRefl _)).eqTrans
            (poly_act_zero_coeff q' F' R' S' N' _))).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))).eqTrans ?_
      exact poly_mod_zero q' F' R' S' N' G' d' hq hF hR hG
  exact himp.impE hm

theorem poly_compMod_stabilize [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P k A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P k ≐ P)
    (hkm : Γ ⊢[PRAAx] le k m) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P A m ≐ polyCompMod q F R S N G d P A k := by
  have pos := le_trans Common.one_le_two hq
  have hkN : Γ ⊢[PRAAx] le k N := le_trans hkm hmN
  have hs := pc_add_monus k m hkm
  have hlen : Γ ⊢[PRAAx] (le k N ⋏ le (k + monus m k) N) :=
    .andI hkN (le_congr hs.eqSymm (.eqRefl N) hmN)
  have himp : ∀ r : PTm n,
      (Γ ⊢[PRAAx] (le k N ⋏ le (k + r) N) ⟶
        polyCompMod q F R S N G d P A (k + r) ≐ polyCompMod q F R S N G d P A k) := by
    intro r
    ipra_induct r using [subst_polyCompMod]
    · ipra_enter [_h] using [subst_polyCompMod]
      exact poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl _) (add_zero k)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hP] using [subst_polyCompMod]
      ipra_enter [hr] with [ih, pos, hq, hF, hR, hG, hP] using [subst_polyCompMod]
      ipra_scope r' sh Δ shifting [q, F, R, S, N, G, d, P, k, A]
      have hkr_le : Δ ⊢[PRAAx] le (k' + r') N' :=
        le_trans (le_congr (.eqRefl (k' + r')) (add_succ k' r').eqSymm (le_succ_self (k' + r'))) hr.andE₂
      have hprev := ih.impE (.andI hr.andE₁ hkr_le)
      have hltN : Δ ⊢[PRAAx] lt (k' + r') N' := le_congr (add_succ k' r') (.eqRefl N') hr.andE₂
      have hk_le : Δ ⊢[PRAAx] le k' (k' + r') := le_add_right k' r'
      have he0 : Δ ⊢[PRAAx] entry P' (k' + r') ≐ coeffZero q' F' :=
        (entry_congr hP.eqSymm (.eqRefl _)).eqTrans
          (poly_trunc_high q' F' N' P' k' (k' + r') pos hltN hk_le)
      refine (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl P') (.eqRefl A') (add_succ k' r')).eqTrans ?_
      refine (poly_compMod_succ q' F' R' S' N' G' d' P' A' (k' + r')).eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        ((jet_add_congr q' F' N' hprev
          ((jet_act_congr q' F' R' S' N' he0 (.eqRefl _)).eqTrans
            (poly_act_zero_coeff q' F' R' S' N' _))).eqTrans
          (poly_add_zero q' F' N' _ pos
            (poly_compMod_red q' F' R' S' N' G' d' P' A' k' hq hF hR hG)))).eqTrans ?_
      exact poly_compMod_mod_self q' F' R' S' N' G' d' P' A' k' hq hF hR hG
  exact (poly_compMod_congr q F R S N G d (.eqRefl P) (.eqRefl A) hs.eqSymm).eqTrans
    ((himp (monus m k)).impE hlen)

theorem poly_compMod_zero_poly [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetZero q F N) A m ≐ jetZero q F N := by
  refine pc_compMod_zero_of_lt_vanish q F R S N G d (jetZero q F N) A m m hq hF hR hG (le_refl m) ?_
  ipra_enter [hi] with [hmN] using [subst_entry, subst_jetZero, subst_coeffZero]
  exact jet_zero_at _ _ _ _ (lt_of_lt_of_le hi hmN)

theorem poly_compMod_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P Q A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetAdd q F N P Q) A m ≐
      jetAdd q F N (polyCompMod q F R S N G d P A m) (polyCompMod q F R S N G d Q A m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m N ⟶
      polyCompMod q F R S N G d (jetAdd q F N P Q) A m ≐
        jetAdd q F N (polyCompMod q F R S N G d P A m) (polyCompMod q F R S N G d Q A m) := by
    ipra_induct m using [subst_polyCompMod, subst_jetAdd]
    · ipra_enter [_h0] with [pos] using [subst_polyCompMod, subst_jetAdd]
      exact (poly_compMod_zero q F R S N G d _ A).eqTrans
        ((poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
          (jet_add_congr q F N (poly_compMod_zero q F R S N G d P A).eqSymm
            (poly_compMod_zero q F R S N G d Q A).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetAdd]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetAdd]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, Q, A]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hact : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry (jetAdd q' F' N' P' Q') m') (polyModPow q' F' R' S' N' G' d' A' m') ≐
          jetAdd q' F' N'
            (jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' A' m'))
            (jetAct q' F' R' S' N' (entry Q' m') (polyModPow q' F' R' S' N' G' d' A' m')) :=
        (jet_act_congr q' F' R' S' N' (jet_add_at q' F' N' P' Q' m' hm') (.eqRefl _)).eqTrans
          (poly_act_add_coeff q' F' R' S' N' (entry P' m') (entry Q' m') _ pos)
      refine (poly_compMod_succ q' F' R' S' N' G' d' (jetAdd q' F' N' P' Q') A' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hprev hact)).eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        (pc_jet_add_interchange q' F' N' _ _ _ _ pos)).eqTrans ?_
      exact (poly_mod_add q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans
        (jet_add_congr q' F' N'
          (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm
          (poly_compMod_succ q' F' R' S' N' G' d' Q' A' m').eqSymm)
  exact himp.impE hmN

theorem poly_compMod_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetAct q F R S N c P) A m ≐
      jetAct q F R S N c (polyCompMod q F R S N G d P A m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m N ⟶
      polyCompMod q F R S N G d (jetAct q F R S N c P) A m ≐
        jetAct q F R S N c (polyCompMod q F R S N G d P A m) := by
    ipra_induct m using [subst_polyCompMod, subst_jetAct]
    · ipra_enter [_h0] with [pos] using [subst_polyCompMod, subst_jetAct]
      exact (poly_compMod_zero q F R S N G d _ A).eqTrans
        ((poly_act_zero_poly q F R S N c pos).eqSymm.eqTrans
          (jet_act_congr q F R S N (.eqRefl c) (poly_compMod_zero q F R S N G d P A).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetAct]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyCompMod, subst_jetAct]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, c, P, A]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hact : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry (jetAct q' F' R' S' N' c' P') m') (polyModPow q' F' R' S' N' G' d' A' m') ≐
          jetAct q' F' R' S' N' c'
            (jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' A' m')) :=
        (jet_act_congr q' F' R' S' N' (jet_act_at q' F' R' S' N' c' P' m' hm') (.eqRefl _)).eqTrans
          (jet_act_pair q' F' R' S' N' c' (entry P' m') _ hq hF hR).eqSymm
      refine (poly_compMod_succ q' F' R' S' N' G' d' _ A' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        ((jet_add_congr q' F' N' hprev hact).eqTrans
          (poly_act_add_poly q' F' R' S' N' c' _ _ pos).eqSymm)).eqTrans ?_
      exact (poly_mod_act q' F' R' S' N' G' d' c' _ hq hF hR hG).eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl c')
          (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm)
  exact himp.impE hmN

theorem poly_compMod_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetScale q F N a P) A m ≐
      jetScale q F N a (polyCompMod q F R S N G d P A m) := by
  let z := coeffScale q F a (coeffUnit q F R S)
  refine (poly_compMod_congr q F R S N G d
    (poly_act_scale_unit q F R S N a P hq hF hR).eqSymm (.eqRefl A) (.eqRefl m)).eqTrans ?_
  exact (poly_compMod_act q F R S N G d z P A m hq hF hR hG hmN).eqTrans
    (poly_act_scale_unit q F R S N a (polyCompMod q F R S N G d P A m) hq hF hR)

theorem poly_compMod_neg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyNeg q F N P) A m ≐
      polyNeg q F N (polyCompMod q F R S N G d P A m) :=
  poly_compMod_scale q F R S N G d (pred q) P A m hq hF hR hG hmN

theorem poly_compMod_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P Q A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polySub q F N P Q) A m ≐
      polySub q F N (polyCompMod q F R S N G d P A m) (polyCompMod q F R S N G d Q A m) :=
  (poly_compMod_add q F R S N G d P (polyNeg q F N Q) A m hq hF hR hG hmN).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_compMod_neg q F R S N G d Q A m hq hF hR hG hmN))

theorem poly_compMod_monomial_high [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d k c A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hmk : Γ ⊢[PRAAx] le m k) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyMonomial q F N k c) A m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  refine pc_compMod_zero_of_lt_vanish q F R S N G d (polyMonomial q F N k c) A m m
    hq hF hR hG (le_refl m) ?_
  ipra_enter [hi] with [pos, hmk, hmN] using [subst_entry, subst_polyMonomial, subst_coeffZero]
  exact poly_monomial_miss _ _ _ _ _ _ pos (lt_of_lt_of_le hi hmN)
    (Common.ne_of_lt (lt_of_lt_of_le hi hmk))

theorem poly_compMod_monomial [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d k c A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hkm : Γ ⊢[PRAAx] lt k m) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyMonomial q F N k c) A m ≐
      jetAct q F R S N c (polyModPow q F R S N G d A k) := by
  have pos := le_trans Common.one_le_two hq
  have hkN : Γ ⊢[PRAAx] lt k N := lt_of_lt_of_le hkm hmN
  have htr : Γ ⊢[PRAAx] polyTrunc q F N (polyMonomial q F N k c) (succ k) ≐
      polyMonomial q F N k c :=
    poly_trunc_monomial q F N k c (succ k) pos (Common.lt_succ_of_le (le_refl k))
  have hstab := poly_compMod_stabilize q F R S N G d (polyMonomial q F N k c) (succ k) A m
    hq hF hR hG htr hkm hmN
  have hlow := poly_compMod_monomial_high q F R S N G d k c A k hq hF hR hG (le_refl k) (le_of_lt hkN)
  refine hstab.eqTrans ((poly_compMod_succ q F R S N G d _ A k).eqTrans ?_)
  have hact : Γ ⊢[PRAAx] jetAct q F R S N (entry (polyMonomial q F N k c) k) (polyModPow q F R S N G d A k) ≐
      jetAct q F R S N c (polyModPow q F R S N G d A k) :=
    (jet_act_congr q F R S N (poly_monomial_hit q F N k c hkN) (.eqRefl _)).eqTrans
      (pc_jet_act_scale_one_coeff q F R S N c _ pos)
  refine (poly_mod_congr q F R S N G d
    ((jet_add_congr q F N hlow hact).eqTrans
      (poly_zero_add q F N _ pos (poly_act_red q F R S N c _ pos)))).eqTrans ?_
  exact (poly_mod_act q F R S N G d c _ hq hF hR hG).eqTrans
    (jet_act_congr q F R S N (.eqRefl c) (poly_modPow_mod q F R S N G d A k hq hF hR hG))

theorem poly_compMod_const [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hm1 : Γ ⊢[PRAAx] le one m) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetConst q F N c) A m ≐
      jetAct q F R S N c (polyMod q F R S N G d (jetUnit q F R S N)) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] (le one m ⋏ le m N) ⟶
      polyCompMod q F R S N G d (jetConst q F N c) A m ≐
        jetAct q F R S N c (polyMod q F R S N G d (jetUnit q F R S N)) := by
    ipra_induct m using [subst_polyCompMod, subst_jetConst, subst_jetAct, subst_polyMod, subst_jetUnit]
    · ipra_enter [h] using [subst_polyCompMod, subst_jetConst, subst_jetAct, subst_polyMod, subst_jetUnit]
      exact le_lt_absurd _ h.andE₁ (le_refl one)
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using
        [subst_polyCompMod, subst_jetConst, subst_jetAct, subst_polyMod, subst_jetUnit]
      ipra_enter [hm] with [ih, pos, hq, hF, hR, hG] using
        [subst_polyCompMod, subst_jetConst, subst_jetAct, subst_polyMod, subst_jetUnit]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, c, A]
      ipra_cases (zero_or_succ m') as [hm0, hms] with [ih, pos, hq, hF, hR, hG, hm]
      · have h0N : _ ⊢[PRAAx] lt zero N' := le_congr (congrSucc hm0) (.eqRefl N') hm.andE₂
        have he0 : _ ⊢[PRAAx] entry (jetConst q' F' N' c') m' ≐ c' :=
          (entry_congr (.eqRefl _) hm0).eqTrans
            ((sequence_decode constantBody h0N).eqTrans (constant_zero q' F' c'))
        have hcomp0 : _ ⊢[PRAAx] polyCompMod q' F' R' S' N' G' d' (jetConst q' F' N' c') A' m' ≐
            jetZero q' F' N' :=
          (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A') hm0).eqTrans
            (poly_compMod_zero q' F' R' S' N' G' d' _ A')
        have hpow0 : _ ⊢[PRAAx] polyModPow q' F' R' S' N' G' d' A' m' ≐
            polyMod q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') :=
          (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') hm0).eqTrans
            (poly_modPow_zero q' F' R' S' N' G' d' A')
        refine (poly_compMod_succ q' F' R' S' N' G' d' _ A' m').eqTrans ?_
        refine (poly_mod_congr q' F' R' S' N' G' d'
          ((jet_add_congr q' F' N' hcomp0 (jet_act_congr q' F' R' S' N' he0 hpow0)).eqTrans
            (poly_zero_add q' F' N' _ pos (poly_act_red q' F' R' S' N' c' _ pos)))).eqTrans ?_
        exact (poly_mod_act q' F' R' S' N' G' d' c' _ hq hF hR hG).eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl c')
            (poly_mod_idemp q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') hq hF hR hG))
      · have h1m : _ ⊢[PRAAx] le one m' := le_congr (.eqRefl one) hms.eqSymm (zero_lt_succ (pred m'))
        have hmN' : _ ⊢[PRAAx] le m' N' := le_trans (le_succ_self m') hm.andE₂
        have hprev := ih.impE (.andI h1m hmN')
        have he0 : _ ⊢[PRAAx] entry (jetConst q' F' N' c') m' ≐ coeffZero q' F' :=
          (sequence_decode constantBody hm.andE₂).eqTrans
            ((congrInst2 constantBody hms (.eqRefl (constantData q' F' c'))).eqTrans
              (constant_succ q' F' c' (pred m')))
        refine (poly_compMod_succ q' F' R' S' N' G' d' _ A' m').eqTrans ?_
        refine (poly_mod_congr q' F' R' S' N' G' d'
          ((jet_add_congr q' F' N' hprev
            ((jet_act_congr q' F' R' S' N' he0 (.eqRefl _)).eqTrans
              (poly_act_zero_coeff q' F' R' S' N' _))).eqTrans
            (poly_add_zero q' F' N' _ pos (poly_act_red q' F' R' S' N' c' _ pos)))).eqTrans ?_
        exact (poly_mod_act q' F' R' S' N' G' d' c' _ hq hF hR hG).eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl c')
            (poly_mod_idemp q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') hq hF hR hG))
  exact himp.impE (.andI hm1 hmN)

theorem poly_compMod_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hm1 : Γ ⊢[PRAAx] le one m) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetUnit q F R S N) A m ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_compMod_const q F R S N G d (coeffUnit q F R S) A m hq hF hR hG hm1 hmN).eqTrans ?_
  refine (jet_act_congr q F R S N (.eqRefl _) (poly_mod_unit q F R S N G d hq hF hR hG hd)).eqTrans ?_
  exact (poly_act_unit_coeff q F R S N (jetUnit q F R S N) hq hF hR).eqTrans
    (poly_red_of_trunc q F N (jetUnit q F R S N) one pos
      (poly_trunc_unit q F R S N one hq hF hR (le_refl one)))

theorem poly_compMod_indet [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hm2 : Γ ⊢[PRAAx] le two m) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyMonomial q F N one (coeffUnit q F R S)) A m ≐
      polyMod q F R S N G d A := by
  refine (poly_compMod_monomial q F R S N G d one (coeffUnit q F R S) A m hq hF hR hG hm2 hmN).eqTrans ?_
  exact (poly_act_unit_coeff q F R S N _ hq hF hR).eqTrans
    ((jet_scale_congr q F N (.eqRefl one) (poly_modPow_one q F R S N G d A hq hF hR hG hd)).eqTrans
      (poly_mod_red q F R S N G d A hq hF hR hG))

private theorem pc_poly_monomial_zero_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] polyMonomial q F N zero (coeffUnit q F R S) ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  have hred := poly_red_of_trunc q F N (jetUnit q F R S N) one pos
    (poly_trunc_unit q F R S N one hq hF hR (le_refl one))
  refine poly_eq_of_entries q F N _ _ (poly_monomial_red q F N zero (coeffUnit q F R S) pos) hred ?_
  ipra_enter [hi] with [pos, hq, hF, hR, hred] using [subst_polyMonomial, subst_jetUnit, subst_coeffUnit]
  ipra_scope i sh Δ shifting [q, F, R, S, N]
  ipra_cases (zero_or_succ i) as [hz, hs] with [pos, hq, hF, hR, hred, hi]
  · have h0N : _ ⊢[PRAAx] lt zero N' := lt_congr hz (.eqRefl N') hi
    have hL : _ ⊢[PRAAx] entry (polyMonomial q' F' N' zero (coeffUnit q' F' R' S')) i ≐
        coeffScale q' F' one (coeffUnit q' F' R' S') :=
      (entry_congr (.eqRefl _) hz).eqTrans (poly_monomial_hit q' F' N' zero (coeffUnit q' F' R' S') h0N)
    have hunit0 : _ ⊢[PRAAx] entry (jetUnit q' F' R' S' N') i ≐ coeffUnit q' F' R' S' :=
      (entry_congr (.eqRefl _) hz).eqTrans
        ((sequence_decode constantBody h0N).eqTrans (constant_zero q' F' (coeffUnit q' F' R' S')))
    have hsc : _ ⊢[PRAAx] coeffScale q' F' one (coeffUnit q' F' R' S') ≐ coeffUnit q' F' R' S' :=
      (scalar_right_congr q' F' one hunit0.eqSymm).eqTrans
        ((polyRed_at q' F' N' (jetUnit q' F' R' S' N') i hred hi).eqTrans hunit0)
    exact hL.eqTrans (hsc.eqTrans hunit0.eqSymm)
  · have hne : _ ⊢[PRAAx] neg (i ≐ zero) :=
      Order.ne_symm (Common.ne_of_lt (lt_congr (.eqRefl zero) hs.eqSymm (zero_lt_succ (pred i))))
    exact (poly_monomial_miss q' F' N' zero (coeffUnit q' F' R' S') i pos hi hne).eqTrans
      ((sequence_decode constantBody hi).eqTrans
        ((congrInst2 constantBody hs (.eqRefl (constantData q' F' (coeffUnit q' F' R' S')))).eqTrans
          (constant_succ q' F' (coeffUnit q' F' R' S') (pred i)))).eqSymm

private theorem pc_poly_monomial_succ_mul_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hk : Γ ⊢[PRAAx] lt (succ k) N) :
    Γ ⊢[PRAAx] jetMul q F R S N (polyMonomial q F N k (coeffUnit q F R S))
        (polyMonomial q F N one (coeffUnit q F R S)) ≐
      polyMonomial q F N (succ k) (coeffUnit q F R S) := by
  have pos := le_trans Common.one_le_two hq
  refine poly_eq_of_entries q F N _ _ (poly_mul_red q F R S N _ _ pos)
    (poly_monomial_red q F N (succ k) (coeffUnit q F R S) pos) ?_
  ipra_enter [hi] with [pos, hq, hF, hR, hk] using [subst_jetMul, subst_polyMonomial, subst_coeffUnit]
  ipra_scope i sh Δ shifting [q, F, R, S, N, k]
  ipra_cases (lt_or_le i k') as [hlo, hhi] with [pos, hq, hF, hR, hk, hi]
  · exact (poly_monomial_mul_low q' F' R' S' N' k' (coeffUnit q' F' R' S') _ i pos hi hlo).eqTrans
      (poly_monomial_miss q' F' N' (succ k') (coeffUnit q' F' R' S') i pos hi
        (Common.ne_of_lt (lt_of_lt_of_le hlo (le_succ_self k')))).eqSymm
  · refine (poly_monomial_mul_at q' F' R' S' N' k' (coeffUnit q' F' R' S') _ i pos hi hhi).eqTrans ?_
    ipra_cases (eq_or_ne i (succ k')) as [heq, hne] with [pos, hq, hF, hR, hk, hi, hhi]
    · have hm1 : _ ⊢[PRAAx] monus i k' ≐ one :=
        (congrMonus heq (.eqRefl k')).eqTrans
          (Common.monus_of_eq ((add_succ k' zero).eqTrans (congrSucc (add_zero k'))).eqSymm)
      have h1N : _ ⊢[PRAAx] lt one N' := lt_of_le_of_lt (Common.succ_le_succ (zero_le k')) hk
      have he1 : _ ⊢[PRAAx] entry (polyMonomial q' F' N' one (coeffUnit q' F' R' S')) (monus i k') ≐
          coeffScale q' F' one (coeffUnit q' F' R' S') :=
        (entry_congr (.eqRefl _) hm1).eqTrans (poly_monomial_hit q' F' N' one (coeffUnit q' F' R' S') h1N)
      have hmul : _ ⊢[PRAAx] coeffMul q' F' R' S' (coeffUnit q' F' R' S')
          (coeffScale q' F' one (coeffUnit q' F' R' S')) ≐
          coeffScale q' F' one (coeffUnit q' F' R' S') :=
        (coeff_scalar_right q' F' R' S' one (coeffUnit q' F' R' S') (coeffUnit q' F' R' S') pos hF).eqTrans
          (scalar_right_congr q' F' one (unit_square q' F' R' S' hq hF hR))
      have hhit : _ ⊢[PRAAx] coeffScale q' F' one (coeffUnit q' F' R' S') ≐
          entry (polyMonomial q' F' N' (succ k') (coeffUnit q' F' R' S')) i :=
        (poly_monomial_hit q' F' N' (succ k') (coeffUnit q' F' R' S') hk).eqSymm.eqTrans
          (entry_congr (.eqRefl _) heq.eqSymm)
      exact (mul_pair_congr q' F' R' S' (.eqRefl _) he1).eqTrans (hmul.eqTrans hhit)
    · have hmikN : _ ⊢[PRAAx] lt (monus i k') N' := lt_of_le_of_lt (Common.monus_le_self i k') hi
      have hne1 : _ ⊢[PRAAx] neg (monus i k' ≐ one) :=
        .impI (.impE hne.wk
          ((pc_add_monus k' i hhi.wk).eqSymm.eqTrans
            ((congrAdd (.eqRefl k') Prf.hyp0).eqTrans
              ((add_succ k' zero).eqTrans (congrSucc (add_zero k'))))))
      exact (mul_pair_congr q' F' R' S' (.eqRefl _)
        (poly_monomial_miss q' F' N' one (coeffUnit q' F' R' S') (monus i k') pos hmikN hne1)).eqTrans
        ((empty_product q' F' R' S' (coeffUnit q' F' R' S')).eqTrans
          (poly_monomial_miss q' F' N' (succ k') (coeffUnit q' F' R' S') i pos hi hne).eqSymm)

theorem poly_modPow_indet [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hkN : Γ ⊢[PRAAx] le (two * d + succ k) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyMonomial q F N one (coeffUnit q F R S)) k ≐
      polyMod q F R S N G d (polyMonomial q F N k (coeffUnit q F R S)) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (two * d + succ k) N ⟶
      polyModPow q F R S N G d (polyMonomial q F N one (coeffUnit q F R S)) k ≐
        polyMod q F R S N G d (polyMonomial q F N k (coeffUnit q F R S)) := by
    ipra_induct k using [subst_polyModPow, subst_polyMod, subst_polyMonomial, subst_coeffUnit]
    · ipra_enter [_h0] with [hq, hF, hR, hG] using
        [subst_polyModPow, subst_polyMod, subst_polyMonomial, subst_coeffUnit]
      exact (poly_modPow_zero q F R S N G d _).eqTrans
        (poly_mod_congr q F R S N G d (pc_poly_monomial_zero_unit q F R S N hq hF hR).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd] using
        [subst_polyModPow, subst_polyMod, subst_polyMonomial, subst_coeffUnit]
      ipra_enter [hk] with [ih, pos, hq, hF, hR, hG, hd] using
        [subst_polyModPow, subst_polyMod, subst_polyMonomial, subst_coeffUnit]
      ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d]
      have hk_prev : Δ ⊢[PRAAx] le (two * d' + succ k') N' :=
        le_trans (le_congr (.eqRefl _) (add_succ (two * d') (succ k')).eqSymm
          (le_succ_self (two * d' + succ k'))) hk
      have hih := ih.impE hk_prev
      have h2dN : Δ ⊢[PRAAx] le ((d' + k') + (d' + one)) N' :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] two * d' + succ k' ≐ (d' + k') + (d' + one)) (.eqRefl N') hk_prev
      have hskN : Δ ⊢[PRAAx] lt (succ k') N' :=
        le_trans (le_congr (zero_add (succ (succ k'))) (.eqRefl _)
          (Common.add_le_add (zero_le (two * d')) (le_refl (succ (succ k'))))) hk
      have hkdk : Δ ⊢[PRAAx] lt k' (d' + k') :=
        le_congr ((succ_add zero k').eqTrans (congrSucc (zero_add k'))) (.eqRefl (d' + k'))
          (Common.add_le_add hd (le_refl k'))
      have h1d1 : Δ ⊢[PRAAx] lt one (d' + one) :=
        le_congr ((succ_add zero one).eqTrans (congrSucc (zero_add one))) (.eqRefl (d' + one))
          (Common.add_le_add hd (le_refl one))
      have htrA := poly_trunc_monomial q' F' N' k' (coeffUnit q' F' R' S') (d' + k') pos hkdk
      have htrB := poly_trunc_monomial q' F' N' one (coeffUnit q' F' R' S') (d' + one) pos h1d1
      refine (poly_modPow_succ q' F' R' S' N' G' d' _ k').eqTrans ?_
      refine (poly_modMul_congr q' F' R' S' N' G' d' hih (.eqRefl _)).eqTrans ?_
      refine (poly_modMul_mod_left q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans ?_
      refine (poly_mod_mul_eq_modMul q' F' R' S' N' G' d' _ _ k' one hq hF hR hG htrA htrB h2dN).eqSymm.eqTrans ?_
      exact poly_mod_congr q' F' R' S' N' G' d' (pc_poly_monomial_succ_mul_unit q' F' R' S' N' k' hq hF hR hskN)
  exact himp.impE hkN

theorem poly_compMod_at_indet [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hmN : Γ ⊢[PRAAx] le (two * d + m) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (polyMonomial q F N one (coeffUnit q F R S)) m ≐
      polyMod q F R S N G d (polyTrunc q F N P m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (two * d + m) N ⟶
      polyCompMod q F R S N G d P (polyMonomial q F N one (coeffUnit q F R S)) m ≐
        polyMod q F R S N G d (polyTrunc q F N P m) := by
    ipra_induct m using [subst_polyCompMod, subst_polyMonomial, subst_coeffUnit, subst_polyMod, subst_polyTrunc]
    · ipra_enter [_h0] with [pos, hq, hF, hR, hG] using
        [subst_polyCompMod, subst_polyMonomial, subst_coeffUnit, subst_polyMod, subst_polyTrunc]
      exact (poly_compMod_zero q F R S N G d P _).eqTrans
        ((poly_mod_zero q F R S N G d hq hF hR hG).eqSymm.eqTrans
          (poly_mod_congr q F R S N G d
            (poly_zero_of_trunc_zero q F N (polyTrunc q F N P zero) pos
              (poly_trunc_idemp q F N P zero pos)).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd] using
        [subst_polyCompMod, subst_polyMonomial, subst_coeffUnit, subst_polyMod, subst_polyTrunc]
      ipra_enter [hm] with [ih, pos, hq, hF, hR, hG, hd] using
        [subst_polyCompMod, subst_polyMonomial, subst_coeffUnit, subst_polyMod, subst_polyTrunc]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P]
      have hm_prev : Δ ⊢[PRAAx] le (two * d' + m') N' :=
        le_trans (le_congr (.eqRefl _) (add_succ (two * d') m').eqSymm (le_succ_self (two * d' + m'))) hm
      have hih := ih.impE hm_prev
      have hmN' : _ ⊢[PRAAx] lt m' N' :=
        le_trans (le_congr (zero_add (succ m')) (.eqRefl _)
          (Common.add_le_add (zero_le (two * d')) (le_refl (succ m')))) hm
      have hpow := poly_modPow_indet q' F' R' S' N' G' d' m' hq hF hR hG hd hm
      have hmon_red : Δ ⊢[PRAAx] jetAct q' F' R' S' N' (entry P' m')
          (polyModPow q' F' R' S' N' G' d' (polyMonomial q' F' N' one (coeffUnit q' F' R' S')) m') ≐
          polyMod q' F' R' S' N' G' d' (polyMonomial q' F' N' m' (entry P' m')) := by
        refine (jet_act_congr q' F' R' S' N' (.eqRefl _) hpow).eqTrans ?_
        refine (poly_mod_act q' F' R' S' N' G' d' (entry P' m') _ hq hF hR hG).eqSymm.eqTrans ?_
        refine poly_mod_congr q' F' R' S' N' G' d' ?_
        refine poly_eq_of_entries q' F' N' _ _
          (poly_act_red q' F' R' S' N' (entry P' m') _ pos)
          (poly_monomial_red q' F' N' m' (entry P' m') pos) ?_
        ipra_enter [hi] with [pos, hq, hF, hR, hmN'] using
          [subst_jetAct, subst_polyMonomial, subst_coeffUnit, subst_entry]
        ipra_scope i sh1 Δ1 shifting [q', F', R', S', N', P', m']
        ipra_cases (eq_or_ne i m'') as [heq, hne] with [pos, hq, hF, hR, hmN', hi]
        · have hm_hit : _ ⊢[PRAAx] entry (polyMonomial q'' F'' N'' m'' (coeffUnit q'' F'' R'' S'')) i ≐
              coeffScale q'' F'' one (coeffUnit q'' F'' R'' S'') :=
            (entry_congr (.eqRefl _) heq).eqTrans (poly_monomial_hit q'' F'' N'' m'' _ hmN')
          have hmul : _ ⊢[PRAAx] coeffMul q'' F'' R'' S'' (entry P'' m'')
              (coeffScale q'' F'' one (coeffUnit q'' F'' R'' S'')) ≐
              coeffScale q'' F'' one (entry P'' m'') :=
            (coeff_scalar_right q'' F'' R'' S'' one (entry P'' m'') (coeffUnit q'' F'' R'' S'') pos hF).eqTrans
              ((scalar_right_congr q'' F'' one
                ((coeff_mul_comm q'' F'' R'' S'' (entry P'' m'') (coeffUnit q'' F'' R'' S'') pos hF).eqTrans
                  (UnitalCoefficients.unit_action q'' F'' R'' S'' (entry P'' m'') hq hF hR))).eqTrans
                (coeff_scale_one_scale q'' F'' one (entry P'' m'') pos))
          have hrhs : _ ⊢[PRAAx] coeffScale q'' F'' one (entry P'' m'') ≐
              entry (polyMonomial q'' F'' N'' m'' (entry P'' m'')) i :=
            (poly_monomial_hit q'' F'' N'' m'' (entry P'' m'') hmN').eqSymm.eqTrans
              (entry_congr (.eqRefl _) heq.eqSymm)
          exact (jet_act_at q'' F'' R'' S'' N'' (entry P'' m'') _ i hi).eqTrans
            ((mul_pair_congr q'' F'' R'' S'' (.eqRefl _) hm_hit).eqTrans (hmul.eqTrans hrhs))
        · exact (jet_act_at q'' F'' R'' S'' N'' (entry P'' m'') _ i hi).eqTrans
            ((mul_pair_congr q'' F'' R'' S'' (.eqRefl _)
              (poly_monomial_miss q'' F'' N'' m'' (coeffUnit q'' F'' R'' S'') i pos hi hne)).eqTrans
              ((empty_product q'' F'' R'' S'' (entry P'' m'')).eqTrans
                (poly_monomial_miss q'' F'' N'' m'' (entry P'' m'') i pos hi hne).eqSymm))
      refine (poly_compMod_succ q' F' R' S' N' G' d' P' _ m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hih hmon_red)).eqTrans ?_
      refine (poly_mod_add_mod q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans ?_
      exact poly_mod_congr q' F' R' S' N' G' d' (pc_poly_trunc_succ_split q' F' N' P' m' pos hmN').eqSymm
  exact himp.impE hmN

theorem poly_compMod_self_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h3d : Γ ⊢[PRAAx] le (two * d + succ d) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d G (polyMonomial q F N one (coeffUnit q F R S)) (succ d) ≐
      jetZero q F N :=
  (poly_compMod_at_indet q F R S N G d G (succ d) hq hF hR hG hd h3d).eqTrans
    ((poly_mod_congr q F R S N G d hG.andE₂.andE₁).eqTrans (poly_mod_self q F R S N G d hq hF hR hG))

theorem poly_compMod_mul_monomial [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d k c Q A mQ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hkmN : Γ ⊢[PRAAx] le (k + mQ) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N (polyMonomial q F N k c) Q) A (k + mQ) ≐
      polyModMul q F R S N G d
        (jetAct q F R S N c (polyModPow q F R S N G d A k))
        (polyCompMod q F R S N G d Q A mQ) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (k + mQ) N ⟶
      polyCompMod q F R S N G d (jetMul q F R S N (polyMonomial q F N k c) Q) A (k + mQ) ≐
        polyModMul q F R S N G d
          (jetAct q F R S N c (polyModPow q F R S N G d A k))
          (polyCompMod q F R S N G d Q A mQ) := by
    ipra_induct mQ using [subst_polyCompMod, subst_jetMul, subst_polyMonomial,
      subst_polyModMul, subst_jetAct, subst_polyModPow]
    · ipra_enter [hk0] with [pos, hq, hF, hR, hG] using
        [subst_polyCompMod, subst_jetMul, subst_polyMonomial, subst_polyModMul, subst_jetAct, subst_polyModPow]
      have hkN : (le (k + zero) N :: Γ) ⊢[PRAAx] le k N :=
        le_congr (add_zero k) (.eqRefl N) hk0
      have hv : (le (k + zero) N :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
          entry (Syn.shift (jetMul q F R S N (polyMonomial q F N k c) Q)) (var 0) ≐
            coeffZero (Syn.shift q) (Syn.shift F)) := by
        ipra_enter [hi] with [pos, hkN] using [subst_entry, subst_jetMul, subst_polyMonomial, subst_coeffZero]
        exact poly_monomial_mul_low _ _ _ _ _ _ _ _ _ pos (lt_of_lt_of_le hi hkN) hi
      have hL : (le (k + zero) N :: Γ) ⊢[PRAAx]
          polyCompMod q F R S N G d (jetMul q F R S N (polyMonomial q F N k c) Q) A (k + zero) ≐
          jetZero q F N :=
        (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl A) (add_zero k)).eqTrans
          (pc_compMod_zero_of_lt_vanish q F R S N G d _ A k k hq hF hR hG (le_refl k) hv)
      have hR' : (le (k + zero) N :: Γ) ⊢[PRAAx]
          polyModMul q F R S N G d (jetAct q F R S N c (polyModPow q F R S N G d A k))
            (polyCompMod q F R S N G d Q A zero) ≐ jetZero q F N :=
        (poly_modMul_congr q F R S N G d (.eqRefl _) (poly_compMod_zero q F R S N G d Q A)).eqTrans
          (poly_modMul_zero_right q F R S N G d _ hq hF hR hG)
      exact hL.eqTrans hR'.eqSymm
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d] using
        [subst_polyCompMod, subst_jetMul, subst_polyMonomial, subst_polyModMul, subst_jetAct, subst_polyModPow]
      ipra_enter [hkm'] with [ih, pos, hq, hF, hR, hG, hd, h2d] using
        [subst_polyCompMod, subst_jetMul, subst_polyMonomial, subst_polyModMul, subst_jetAct, subst_polyModPow]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, k, c, Q, A]
      have hprev_le : Δ ⊢[PRAAx] le (k' + m') N' :=
        le_trans (le_congr (.eqRefl _) (add_succ k' m').eqSymm (le_succ_self (k' + m'))) hkm'
      have hprev := ih.impE hprev_le
      have hkm_lt : Δ ⊢[PRAAx] lt (k' + m') N' :=
        le_congr (add_succ k' m') (.eqRefl N') hkm'
      have hk_le : Δ ⊢[PRAAx] le k' (k' + m') := le_add_right k' m'
      have hm_monus : Δ ⊢[PRAAx] monus (k' + m') k' ≐ m' := Common.monus_of_eq (.eqRefl (k' + m'))
      have hentry : Δ ⊢[PRAAx] entry (jetMul q' F' R' S' N' (polyMonomial q' F' N' k' c') Q') (k' + m') ≐
          coeffMul q' F' R' S' c' (entry Q' m') :=
        (poly_monomial_mul_at q' F' R' S' N' k' c' Q' (k' + m') pos hkm_lt hk_le).eqTrans
          (mul_pair_congr q' F' R' S' (.eqRefl c') (entry_congr (.eqRefl Q') hm_monus))
      have hpow_add := poly_modPow_add q' F' R' S' N' G' d' A' k' m' hq hF hR hG hd h2d
      let P0 := jetAct q' F' R' S' N' c' (polyModPow q' F' R' S' N' G' d' A' k')
      let Qm := polyCompMod q' F' R' S' N' G' d' Q' A' m'
      have hterm : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry (jetMul q' F' R' S' N' (polyMonomial q' F' N' k' c') Q') (k' + m'))
            (polyModPow q' F' R' S' N' G' d' A' (k' + m')) ≐
          polyModMul q' F' R' S' N' G' d' P0
            (jetAct q' F' R' S' N' (entry Q' m') (polyModPow q' F' R' S' N' G' d' A' m')) := by
        refine (jet_act_congr q' F' R' S' N' hentry hpow_add).eqTrans ?_
        refine (jet_act_pair q' F' R' S' N' c' (entry Q' m') _ hq hF hR).eqSymm.eqTrans ?_
        refine (jet_act_congr q' F' R' S' N' (.eqRefl c')
          (pc_poly_modMul_act_right q' F' R' S' N' G' d' (entry Q' m') _ _ hq hF hR hG).eqSymm).eqTrans ?_
        exact (poly_modMul_act_left q' F' R' S' N' G' d' c'
          (polyModPow q' F' R' S' N' G' d' A' k') _ hq hF hR hG).eqSymm
      refine (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A') (add_succ k' m')).eqTrans ?_
      refine (poly_compMod_succ q' F' R' S' N' G' d' _ A' (k' + m')).eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hprev hterm)).eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        (poly_modMul_add_right q' F' R' S' N' G' d' P0 Qm _ hq hF hR hG).eqSymm).eqTrans ?_
      exact (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' _ hq hF hR hG
        (poly_modMul_trunc q' F' R' S' N' G' d' P0 _ hq hF hR hG)).eqTrans
        ((poly_modMul_mod_right q' F' R' S' N' G' d' P0 _ hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl P0)
            (poly_compMod_succ q' F' R' S' N' G' d' Q' A' m').eqSymm))
  exact himp.impE hkmN

theorem poly_compMod_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P Q A mP mQ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P mP ≐ P) (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q mQ ≐ Q)
    (hsum : Γ ⊢[PRAAx] le (mP + mQ) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N P Q) A (mP + mQ) ≐
      polyModMul q F R S N G d (polyCompMod q F R S N G d P A mP) (polyCompMod q F R S N G d Q A mQ) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le (mP + mQ) N ⟶
      polyCompMod q F R S N G d (jetMul q F R S N (polyTrunc q F N P mP) Q) A (mP + mQ) ≐
        polyModMul q F R S N G d (polyCompMod q F R S N G d P A mP) (polyCompMod q F R S N G d Q A mQ) := by
    ipra_induct mP using [subst_polyCompMod, subst_jetMul, subst_polyTrunc, subst_polyModMul]
    · ipra_enter [hs0] with [pos, hq, hF, hR, hG] using
        [subst_polyCompMod, subst_jetMul, subst_polyTrunc, subst_polyModMul]
      have hP0 := poly_zero_of_trunc_zero q F N (polyTrunc q F N P zero) pos
        (poly_trunc_idemp q F N P zero pos)
      have hPQ0 : _ ⊢[PRAAx] jetMul q F R S N (polyTrunc q F N P zero) Q ≐ jetZero q F N :=
        (jet_mul_congr q F R S N hP0 (.eqRefl Q)).eqTrans
          ((jet_mul_comm q F R S N (jetZero q F N) Q pos hF).eqTrans (jet_mul_zero q F R S N Q))
      have hL : _ ⊢[PRAAx]
          polyCompMod q F R S N G d (jetMul q F R S N (polyTrunc q F N P zero) Q) A (zero + mQ) ≐
          jetZero q F N :=
        (poly_compMod_congr q F R S N G d hPQ0 (.eqRefl A) (.eqRefl _)).eqTrans
          (poly_compMod_zero_poly q F R S N G d A (zero + mQ) hq hF hR hG hs0)
      have hR' : _ ⊢[PRAAx] polyModMul q F R S N G d (polyCompMod q F R S N G d P A zero)
          (polyCompMod q F R S N G d Q A mQ) ≐ jetZero q F N :=
        (poly_modMul_congr q F R S N G d (poly_compMod_zero q F R S N G d P A) (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)
      exact hL.eqTrans hR'.eqSymm
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hQ] using
        [subst_polyCompMod, subst_jetMul, subst_polyTrunc, subst_polyModMul]
      ipra_enter [hp2] with [ih, pos, hq, hF, hR, hG, hd, h2d, hQ] using
        [subst_polyCompMod, subst_jetMul, subst_polyTrunc, subst_polyModMul]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, Q, A, mQ]
      have hm'N : Δ ⊢[PRAAx] lt m' N' := le_trans (le_add_right (succ m') mQ') hp2
      have hstep_le : Δ ⊢[PRAAx] le (m' + mQ') (succ m' + mQ') :=
        le_congr (.eqRefl (m' + mQ')) (succ_add m' mQ').eqSymm (le_succ_self (m' + mQ'))
      have hprev_sum : Δ ⊢[PRAAx] le (m' + mQ') N' := le_trans hstep_le hp2
      have hih := ih.impE hprev_sum
      let P0 := polyTrunc q' F' N' P' m'
      let M := polyMonomial q' F' N' m' (entry P' m')
      have hP0_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' P0 m' ≐ P0 := poly_trunc_idemp q' F' N' P' m' pos
      have hmul_split : Δ ⊢[PRAAx] jetMul q' F' R' S' N' (polyTrunc q' F' N' P' (succ m')) Q' ≐
          jetAdd q' F' N' (jetMul q' F' R' S' N' P0 Q') (jetMul q' F' R' S' N' M Q') :=
        (jet_mul_congr q' F' R' S' N' (pc_poly_trunc_succ_split q' F' N' P' m' pos hm'N) (.eqRefl Q')).eqTrans
          (jet_add_mul q' F' R' S' N' P0 M Q' pos)
      have hP0Q_stab : Δ ⊢[PRAAx]
          polyCompMod q' F' R' S' N' G' d' (jetMul q' F' R' S' N' P0 Q') A' (succ m' + mQ') ≐
          polyModMul q' F' R' S' N' G' d' (polyCompMod q' F' R' S' N' G' d' P' A' m')
            (polyCompMod q' F' R' S' N' G' d' Q' A' mQ') :=
        (poly_compMod_stabilize q' F' R' S' N' G' d' (jetMul q' F' R' S' N' P0 Q') (m' + mQ') A' (succ m' + mQ')
          hq hF hR hG (poly_trunc_mul q' F' R' S' N' P0 Q' m' mQ' pos hP0_tr hQ)
          hstep_le hp2).eqTrans hih
      have hM_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' M (succ m') ≐ M :=
        poly_trunc_monomial q' F' N' m' (entry P' m') (succ m') pos (Common.lt_succ_of_le (le_refl m'))
      have hMQ_stab : Δ ⊢[PRAAx]
          polyCompMod q' F' R' S' N' G' d' (jetMul q' F' R' S' N' M Q') A' (succ m' + mQ') ≐
          polyModMul q' F' R' S' N' G' d'
            (jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' A' m'))
            (polyCompMod q' F' R' S' N' G' d' Q' A' mQ') :=
        (poly_compMod_stabilize q' F' R' S' N' G' d' (jetMul q' F' R' S' N' M Q') (m' + mQ') A' (succ m' + mQ')
          hq hF hR hG (poly_trunc_mul_succ_left q' F' R' S' N' M Q' m' mQ' pos hM_tr hQ)
          hstep_le hp2).eqTrans
          (poly_compMod_mul_monomial q' F' R' S' N' G' d' m' (entry P' m') Q' A' mQ'
            hq hF hR hG hd h2d hprev_sum)
      have hL : Δ ⊢[PRAAx]
          polyCompMod q' F' R' S' N' G' d' (jetMul q' F' R' S' N' (polyTrunc q' F' N' P' (succ m')) Q') A'
            (succ m' + mQ') ≐
          jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyCompMod q' F' R' S' N' G' d' P' A' m')
              (polyCompMod q' F' R' S' N' G' d' Q' A' mQ'))
            (polyModMul q' F' R' S' N' G' d'
              (jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' A' m'))
              (polyCompMod q' F' R' S' N' G' d' Q' A' mQ')) :=
        (poly_compMod_congr q' F' R' S' N' G' d' hmul_split (.eqRefl A') (.eqRefl _)).eqTrans
          ((poly_compMod_add q' F' R' S' N' G' d' _ _ A' (succ m' + mQ') hq hF hR hG hp2).eqTrans
            (jet_add_congr q' F' N' hP0Q_stab hMQ_stab))
      exact hL.eqTrans
        ((poly_modMul_add_left q' F' R' S' N' G' d' _ _ _ hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_mod_left q' F' R' S' N' G' d' _ _ hq hF hR hG).eqSymm.eqTrans
            (poly_modMul_congr q' F' R' S' N' G' d'
              (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm (.eqRefl _))))
  exact (poly_compMod_congr q F R S N G d (jet_mul_congr q F R S N hP.eqSymm (.eqRefl Q))
    (.eqRefl A) (.eqRefl _)).eqTrans (himp.impE hsum)

theorem poly_compMod_mul_deg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P Q A dP dQ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ dP) ≐ P)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q (succ dQ) ≐ Q)
    (hsum : Γ ⊢[PRAAx] le (succ (dP + dQ)) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N P Q) A (succ (dP + dQ)) ≐
      polyModMul q F R S N G d
        (polyCompMod q F R S N G d P A (succ dP))
        (polyCompMod q F R S N G d Q A (succ dQ)) := by
  have pos := le_trans Common.one_le_two hq
  have hdPN : Γ ⊢[PRAAx] lt dP N := lt_of_lt_of_le (Common.lt_succ_of_le (le_add_right dP dQ)) hsum
  have hsum_dp : Γ ⊢[PRAAx] le (dP + succ dQ) N :=
    le_congr (add_succ dP dQ).eqSymm (.eqRefl N) hsum
  let P0 := polyTrunc q F N P dP
  let M := polyMonomial q F N dP (entry P dP)
  have hP_split : Γ ⊢[PRAAx] P ≐ jetAdd q F N P0 M :=
    hP.eqSymm.eqTrans (pc_poly_trunc_succ_split q F N P dP pos hdPN)
  have hP0_tr : Γ ⊢[PRAAx] polyTrunc q F N P0 dP ≐ P0 := poly_trunc_idemp q F N P dP pos
  have hmul_split : Γ ⊢[PRAAx] jetMul q F R S N P Q ≐
      jetAdd q F N (jetMul q F R S N P0 Q) (jetMul q F R S N M Q) :=
    (jet_mul_congr q F R S N hP_split (.eqRefl Q)).eqTrans
      (jet_add_mul q F R S N P0 M Q pos)
  have hT1 : Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N P0 Q) A (succ (dP + dQ)) ≐
      polyModMul q F R S N G d (polyCompMod q F R S N G d P0 A dP) (polyCompMod q F R S N G d Q A (succ dQ)) :=
    (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl A) (add_succ dP dQ).eqSymm).eqTrans
      (poly_compMod_mul q F R S N G d P0 Q A dP (succ dQ) hq hF hR hG hd h2d hP0_tr hQ hsum_dp)
  have hT2 : Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N M Q) A (succ (dP + dQ)) ≐
      polyModMul q F R S N G d
        (jetAct q F R S N (entry P dP) (polyModPow q F R S N G d A dP))
        (polyCompMod q F R S N G d Q A (succ dQ)) :=
    (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl A) (add_succ dP dQ).eqSymm).eqTrans
      (poly_compMod_mul_monomial q F R S N G d dP (entry P dP) Q A (succ dQ) hq hF hR hG hd h2d hsum_dp)
  have hL : Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N P Q) A (succ (dP + dQ)) ≐
      jetAdd q F N
        (polyModMul q F R S N G d (polyCompMod q F R S N G d P0 A dP) (polyCompMod q F R S N G d Q A (succ dQ)))
        (polyModMul q F R S N G d
          (jetAct q F R S N (entry P dP) (polyModPow q F R S N G d A dP))
          (polyCompMod q F R S N G d Q A (succ dQ))) :=
    (poly_compMod_congr q F R S N G d hmul_split (.eqRefl A) (.eqRefl _)).eqTrans
      ((poly_compMod_add q F R S N G d _ _ A (succ (dP + dQ)) hq hF hR hG hsum).eqTrans
        (jet_add_congr q F N hT1 hT2))
  have hP_comp : Γ ⊢[PRAAx] polyCompMod q F R S N G d P A (succ dP) ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyCompMod q F R S N G d P0 A dP)
          (jetAct q F R S N (entry P dP) (polyModPow q F R S N G d A dP))) :=
    (poly_compMod_succ q F R S N G d P A dP).eqTrans
      (poly_mod_congr q F R S N G d
        (jet_add_congr q F N
          (poly_compMod_trunc_outer q F R S N G d P dP A dP pos (le_refl dP) (le_of_lt hdPN)).eqSymm
          (.eqRefl _)))
  exact hL.eqTrans
    ((poly_modMul_add_left q F R S N G d _ _ _ hq hF hR hG).eqSymm.eqTrans
      ((poly_modMul_mod_left q F R S N G d _ _ hq hF hR hG).eqSymm.eqTrans
        (poly_modMul_congr q F R S N G d hP_comp.eqSymm (.eqRefl _))))

theorem poly_compMod_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P dP A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ dP) ≐ P)
    (hkN : Γ ⊢[PRAAx] le (succ (dP * k)) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetPower q F R S N P k) A (succ (dP * k)) ≐
      polyModPow q F R S N G d (polyCompMod q F R S N G d P A (succ dP)) k := by
  have himp : Γ ⊢[PRAAx] le (succ (dP * k)) N ⟶
      polyCompMod q F R S N G d (jetPower q F R S N P k) A (succ (dP * k)) ≐
        polyModPow q F R S N G d (polyCompMod q F R S N G d P A (succ dP)) k := by
    ipra_induct k using [subst_polyCompMod, subst_jetPower, subst_polyModPow]
    · ipra_enter [hk0] with [hq, hF, hR, hG, hd] using [subst_polyCompMod, subst_jetPower, subst_polyModPow]
      have h1N : _ ⊢[PRAAx] le one N :=
        le_congr (congrSucc (mul_zero dP)) (.eqRefl N) hk0
      refine (poly_compMod_congr q F R S N G d (jet_power_zero q F R S N P) (.eqRefl A)
        (congrSucc (mul_zero dP))).eqTrans ?_
      exact (poly_compMod_unit q F R S N G d A one hq hF hR hG hd (le_refl one) h1N).eqTrans
        (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqSymm
    · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d, hP] using
        [subst_polyCompMod, subst_jetPower, subst_polyModPow]
      ipra_enter [hk] with [ih, hq, hF, hR, hG, hd, h2d, hP] using
        [subst_polyCompMod, subst_jetPower, subst_polyModPow]
      ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, P, dP, A]
      have hk_prev : Δ ⊢[PRAAx] le (succ (dP' * k')) N' :=
        le_trans (Common.succ_le_succ
          (le_congr (.eqRefl _) (mul_succ dP' k').eqSymm
            (le_add_right (dP' * k') dP'))) hk
      have hih := ih.impE hk_prev
      have hpk_tr := poly_trunc_power_succ q' F' R' S' N' P' dP' k' hq hF hR hP
      have hsum : Δ ⊢[PRAAx] le (succ (dP' * k' + dP')) N' :=
        le_congr (congrSucc (mul_succ dP' k')) (.eqRefl N') hk
      refine (poly_compMod_congr q' F' R' S' N' G' d'
        (jet_power_succ q' F' R' S' N' P' k') (.eqRefl A')
        (congrSucc (mul_succ dP' k'))).eqTrans ?_
      refine (poly_compMod_mul_deg q' F' R' S' N' G' d' (jetPower q' F' R' S' N' P' k') P' A'
        (dP' * k') dP' hq hF hR hG hd h2d hpk_tr hP hsum).eqTrans ?_
      exact (poly_modMul_congr q' F' R' S' N' G' d' hih (.eqRefl _)).eqTrans
        (poly_modPow_succ q' F' R' S' N' G' d' _ k').eqSymm
  exact himp.impE hkN

/-! ## Section 2: Taylor Expansions and Newton Step for `polyCompMod` -/

def polyCompModQuotData (q F R S N G d P A H : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT (pairT d P) (pairT A H)))
omit [Coefficients] in
ipra_subst polyCompModQuotData

private def pcCompFirstStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def pcCompFirstStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dPAH := sndT (sndT (var 2))
  let dP := fstT dPAH
  let AH := sndT dPAH
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dP
  let P := sndT dP
  let A := fstT AH
  let H := sndT AH
  polyMod q F R S N G d
    (jetAdd q F N (var 1)
      (jetAct q F R S N (entry P (var 0))
        (polyModPowFirstQuot q F R S N G d A H (var 0))))

/-- Constructive first-order quotient `Q_m` satisfying
`P(A + H) ≡ P(A) + H · Q_m (mod G, T^N)`. -/
def polyCompModFirstQuot (q F R S N G d P A H m : PTm n) : PTm n :=
  ap2 (rec2 pcCompFirstStart pcCompFirstStep) m (polyCompModQuotData q F R S N G d P A H)
omit [Coefficients] in
ipra_subst polyCompModFirstQuot [subst_ap2, subst_polyCompModQuotData]

theorem poly_compMod_firstQuot_congr (q F R S N G d : PTm n) {P P' A A' H H' m m' : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ P') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hH : Γ ⊢[PRAAx] H ≐ H') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d P A H m ≐
      polyCompModFirstQuot q F R S N G d P' A' H' m' := by
  ipra_congr (polyCompModFirstQuot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hP, hA, hH, hm]

theorem poly_compMod_firstQuot_zero (q F R S N G d P A H : PTm n) :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d P A H zero ≐ jetZero q F N := by
  refine (rec2_zero pcCompFirstStart pcCompFirstStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pcCompFirstStart (polyCompModQuotData q F R S N G d P A H) ≐ _
  ipra_eval [inst1, pcCompFirstStart, polyCompModQuotData, subst_jetZero]

theorem poly_compMod_firstQuot_succ (q F R S N G d P A H m : PTm n) :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d P A H (succ m) ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyCompModFirstQuot q F R S N G d P A H m)
          (jetAct q F R S N (entry P m) (polyModPowFirstQuot q F R S N G d A H m))) := by
  refine (rec2_succ pcCompFirstStart pcCompFirstStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pcCompFirstStep m (polyCompModFirstQuot q F R S N G d P A H m)
    (polyCompModQuotData q F R S N G d P A H) ≐ _
  ipra_eval [pcCompFirstStep, polyCompModQuotData, subst_polyMod, subst_jetAdd,
    subst_jetAct, subst_entry, subst_polyModPowFirstQuot]

theorem poly_compMod_firstQuot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCompModFirstQuot q F R S N G d P A H m) d ≐
      polyCompModFirstQuot q F R S N G d P A H m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_compMod_firstQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hz).eqTrans
        (poly_compMod_firstQuot_zero q F R S N G d P A H)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_compMod_firstQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hz).eqTrans
        (poly_compMod_firstQuot_zero q F R S N G d P A H)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_compMod_firstQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hs).eqTrans
        (poly_compMod_firstQuot_succ q F R S N G d P A H (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_compMod_firstQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hs).eqTrans
        (poly_compMod_firstQuot_succ q F R S N G d P A H (pred m))).eqSymm

theorem poly_compMod_firstQuot_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyCompModFirstQuot q F R S N G d P A H m) ≐
      polyCompModFirstQuot q F R S N G d P A H m :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_compMod_firstQuot_trunc q F R S N G d P A H m hq hF hR hG)

private def pcCompTaylorStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def pcCompTaylorStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dPAH := sndT (sndT (var 2))
  let dP := fstT dPAH
  let AH := sndT dPAH
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dP
  let P := sndT dP
  let A := fstT AH
  let H := sndT AH
  polyMod q F R S N G d
    (jetAdd q F N (var 1)
      (jetAct q F R S N (entry P (var 0))
        (polyModPowTaylorQuot q F R S N G d A H (var 0))))

/-- Constructive second-order Taylor remainder quotient `T_m` satisfying
`P(A + H) ≡ P(A) + P'(A) · H + H^2 · T_m (mod G, T^N)`. -/
def polyCompModTaylorQuot (q F R S N G d P A H m : PTm n) : PTm n :=
  ap2 (rec2 pcCompTaylorStart pcCompTaylorStep) m (polyCompModQuotData q F R S N G d P A H)
omit [Coefficients] in
ipra_subst polyCompModTaylorQuot [subst_ap2, subst_polyCompModQuotData]

theorem poly_compMod_taylorQuot_congr (q F R S N G d : PTm n) {P P' A A' H H' m m' : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ P') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hH : Γ ⊢[PRAAx] H ≐ H') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyCompModTaylorQuot q F R S N G d P A H m ≐
      polyCompModTaylorQuot q F R S N G d P' A' H' m' := by
  ipra_congr (polyCompModTaylorQuot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hP, hA, hH, hm]

theorem poly_compMod_taylorQuot_zero (q F R S N G d P A H : PTm n) :
    Γ ⊢[PRAAx] polyCompModTaylorQuot q F R S N G d P A H zero ≐ jetZero q F N := by
  refine (rec2_zero pcCompTaylorStart pcCompTaylorStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pcCompTaylorStart (polyCompModQuotData q F R S N G d P A H) ≐ _
  ipra_eval [inst1, pcCompTaylorStart, polyCompModQuotData, subst_jetZero]

theorem poly_compMod_taylorQuot_succ (q F R S N G d P A H m : PTm n) :
    Γ ⊢[PRAAx] polyCompModTaylorQuot q F R S N G d P A H (succ m) ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyCompModTaylorQuot q F R S N G d P A H m)
          (jetAct q F R S N (entry P m) (polyModPowTaylorQuot q F R S N G d A H m))) := by
  refine (rec2_succ pcCompTaylorStart pcCompTaylorStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pcCompTaylorStep m (polyCompModTaylorQuot q F R S N G d P A H m)
    (polyCompModQuotData q F R S N G d P A H) ≐ _
  ipra_eval [pcCompTaylorStep, polyCompModQuotData, subst_polyMod, subst_jetAdd,
    subst_jetAct, subst_entry, subst_polyModPowTaylorQuot]

theorem poly_compMod_taylorQuot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCompModTaylorQuot q F R S N G d P A H m) d ≐
      polyCompModTaylorQuot q F R S N G d P A H m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_compMod_taylorQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hz).eqTrans
        (poly_compMod_taylorQuot_zero q F R S N G d P A H)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_compMod_taylorQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hz).eqTrans
        (poly_compMod_taylorQuot_zero q F R S N G d P A H)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_compMod_taylorQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hs).eqTrans
        (poly_compMod_taylorQuot_succ q F R S N G d P A H (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_compMod_taylorQuot_congr q F R S N G d (.eqRefl P) (.eqRefl A) (.eqRefl H) hs).eqTrans
        (poly_compMod_taylorQuot_succ q F R S N G d P A H (pred m))).eqSymm

theorem poly_compMod_taylorQuot_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyCompModTaylorQuot q F R S N G d P A H m) ≐
      polyCompModTaylorQuot q F R S N G d P A H m :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_compMod_taylorQuot_trunc q F R S N G d P A H m hq hF hR hG)

theorem poly_compMod_add_first [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (jetAdd q F N A H) m ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyCompMod q F R S N G d P A m)
          (polyModMul q F R S N G d H (polyCompModFirstQuot q F R S N G d P A H m))) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyCompMod, subst_jetAdd, subst_polyMod, subst_polyModMul,
    subst_polyCompModFirstQuot]
  · refine (poly_compMod_zero q F R S N G d P _).eqTrans ?_
    refine (poly_mod_zero q F R S N G d hq hF hR hG).eqSymm.eqTrans ?_
    exact poly_mod_congr q F R S N G d
      ((poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
        (jet_add_congr q F N (poly_compMod_zero q F R S N G d P A).eqSymm
          ((poly_modMul_congr q F R S N G d (.eqRefl H)
            (poly_compMod_firstQuot_zero q F R S N G d P A H)).eqTrans
            (poly_modMul_zero_right q F R S N G d H hq hF hR hG)).eqSymm))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d] using [subst_polyCompMod, subst_jetAdd,
      subst_polyMod, subst_polyModMul, subst_polyCompModFirstQuot]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, A, H]
    let Cm := polyCompMod q' F' R' S' N' G' d' P' A' m'
    let Qm := polyCompModFirstQuot q' F' R' S' N' G' d' P' A' H' m'
    let Pm := polyModPow q' F' R' S' N' G' d' A' m'
    let FP := polyModPowFirstQuot q' F' R' S' N' G' d' A' H' m'
    have hpow := poly_modPow_add_first q' F' R' S' N' G' d' A' H' m' hq hF hR hG h2d
    have hact_split : Δ ⊢[PRAAx]
        jetAct q' F' R' S' N' (entry P' m') (polyModPow q' F' R' S' N' G' d' (jetAdd q' F' N' A' H') m') ≐
        polyMod q' F' R' S' N' G' d'
          (jetAdd q' F' N'
            (jetAct q' F' R' S' N' (entry P' m') Pm)
            (polyModMul q' F' R' S' N' G' d' H' (jetAct q' F' R' S' N' (entry P' m') FP))) := by
      refine (jet_act_congr q' F' R' S' N' (.eqRefl _) hpow).eqTrans ?_
      refine (poly_mod_act q' F' R' S' N' G' d' (entry P' m') _ hq hF hR hG).eqSymm.eqTrans ?_
      exact poly_mod_congr q' F' R' S' N' G' d'
        ((poly_act_add_poly q' F' R' S' N' (entry P' m') Pm _ pos).eqTrans
          (jet_add_congr q' F' N' (.eqRefl _)
            (pc_poly_modMul_act_right q' F' R' S' N' G' d' (entry P' m') H' FP hq hF hR hG).eqSymm))
    refine (poly_compMod_succ q' F' R' S' N' G' d' P' _ m').eqTrans ?_
    refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' ih hact_split)).eqTrans ?_
    refine (poly_mod_add_mod q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans ?_
    refine (poly_mod_congr q' F' R' S' N' G' d'
      (pc_jet_add_interchange q' F' N' Cm _ _ _ pos)).eqTrans ?_
    have hR1 : Δ ⊢[PRAAx] jetAdd q' F' N' Cm (jetAct q' F' R' S' N' (entry P' m') Pm) ≐
        polyMod q' F' R' S' N' G' d' (jetAdd q' F' N' Cm (jetAct q' F' R' S' N' (entry P' m') Pm)) :=
      (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' _ hq hF hR hG
        (poly_trunc_add q' F' N' Cm _ d' pos
          (poly_compMod_trunc q' F' R' S' N' G' d' P' A' m' hq hF hR hG)
          (poly_trunc_act q' F' R' S' N' (entry P' m') Pm d' pos
            (poly_modPow_trunc q' F' R' S' N' G' d' A' m' hq hF hR hG)))).eqSymm
    have hR2 : Δ ⊢[PRAAx]
        jetAdd q' F' N' (polyModMul q' F' R' S' N' G' d' H' Qm)
          (polyModMul q' F' R' S' N' G' d' H' (jetAct q' F' R' S' N' (entry P' m') FP)) ≐
        polyModMul q' F' R' S' N' G' d' H' (polyCompModFirstQuot q' F' R' S' N' G' d' P' A' H' (succ m')) :=
      (poly_modMul_add_right q' F' R' S' N' G' d' H' Qm _ hq hF hR hG).eqSymm.eqTrans
        ((poly_modMul_mod_right q' F' R' S' N' G' d' H' _ hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl H')
            (poly_compMod_firstQuot_succ q' F' R' S' N' G' d' P' A' H' m').eqSymm))
    exact poly_mod_congr q' F' R' S' N' G' d'
      (jet_add_congr q' F' N'
        (hR1.eqTrans (poly_compMod_succ q' F' R' S' N' G' d' P' A' m').eqSymm) hR2)

theorem poly_compMod_firstQuot_taylor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d P A H m ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one))
          (polyModMul q F R S N G d H (polyCompModTaylorQuot q F R S N G d P A H m))) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m N ⟶
      polyCompModFirstQuot q F R S N G d P A H m ≐
        polyMod q F R S N G d
          (jetAdd q F N
            (polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one))
            (polyModMul q F R S N G d H (polyCompModTaylorQuot q F R S N G d P A H m))) := by
    ipra_induct m using [subst_polyCompModFirstQuot, subst_polyMod, subst_jetAdd,
      subst_polyCompMod, subst_polyDeriv, subst_polyModMul, subst_polyCompModTaylorQuot]
    · ipra_enter [_h0] with [pos, hq, hF, hR, hG] using
        [subst_polyCompModFirstQuot, subst_polyMod, subst_jetAdd, subst_polyCompMod,
          subst_polyDeriv, subst_polyModMul, subst_polyCompModTaylorQuot]
      have h0m : (le zero N :: Γ) ⊢[PRAAx] monus (zero : PTm n) one ≐ zero :=
        pc_le_antisymm (monus (zero : PTm n) one) zero (Common.monus_le_self zero one) (zero_le (monus zero one))
      refine (poly_compMod_firstQuot_zero q F R S N G d P A H).eqTrans ?_
      refine (poly_mod_zero q F R S N G d hq hF hR hG).eqSymm.eqTrans ?_
      exact poly_mod_congr q F R S N G d
        ((poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
          (jet_add_congr q F N
            ((poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl A) h0m).eqTrans
              (poly_compMod_zero q F R S N G d (polyDeriv q F N P) A)).eqSymm
            ((poly_modMul_congr q F R S N G d (.eqRefl H)
              (poly_compMod_taylorQuot_zero q F R S N G d P A H)).eqTrans
              (poly_modMul_zero_right q F R S N G d H hq hF hR hG)).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d] using [subst_polyCompModFirstQuot,
        subst_polyMod, subst_jetAdd, subst_polyCompMod, subst_polyDeriv, subst_polyModMul,
        subst_polyCompModTaylorQuot]
      ipra_enter [hm] with [ih, pos, hq, hF, hR, hG, h2d] using [subst_polyCompModFirstQuot,
        subst_polyMod, subst_jetAdd, subst_polyCompMod, subst_polyDeriv, subst_polyModMul,
        subst_polyCompModTaylorQuot]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, P, A, H]
      have hih := ih.impE (le_trans (le_succ_self m') hm)
      let Tm := polyCompModTaylorQuot q' F' R' S' N' G' d' P' A' H' m'
      let Pm1 := polyModPow q' F' R' S' N' G' d' A' (monus m' one)
      let Tp := polyModPowTaylorQuot q' F' R' S' N' G' d' A' H' m'
      let Dm := polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' (monus m' one)
      let ActD := jetAct q' F' R' S' N' (entry P' m') (jetScale q' F' N' m' Pm1)
      let MulTm := polyModMul q' F' R' S' N' G' d' H' Tm
      let MulTp := polyModMul q' F' R' S' N' G' d' H' (jetAct q' F' R' S' N' (entry P' m') Tp)
      have hft := poly_modPow_firstQuot_taylor q' F' R' S' N' G' d' A' H' m' hq hF hR hG h2d
      have hact_ft : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry P' m') (polyModPowFirstQuot q' F' R' S' N' G' d' A' H' m') ≐
          polyMod q' F' R' S' N' G' d'
            (jetAdd q' F' N'
              (jetAct q' F' R' S' N' (entry P' m') (jetScale q' F' N' m' Pm1))
              (polyModMul q' F' R' S' N' G' d' H' (jetAct q' F' R' S' N' (entry P' m') Tp))) := by
        refine (jet_act_congr q' F' R' S' N' (.eqRefl _) hft).eqTrans ?_
        refine (poly_mod_act q' F' R' S' N' G' d' (entry P' m') _ hq hF hR hG).eqSymm.eqTrans ?_
        exact poly_mod_congr q' F' R' S' N' G' d'
          ((poly_act_add_poly q' F' R' S' N' (entry P' m') _ _ pos).eqTrans
            (jet_add_congr q' F' N' (.eqRefl _)
              (pc_poly_modMul_act_right q' F' R' S' N' G' d' (entry P' m') H' Tp hq hF hR hG).eqSymm))
      have hfirst_lin : Δ ⊢[PRAAx]
          polyMod q' F' R' S' N' G' d'
            (jetAdd q' F' N'
              (polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' (monus m' one))
              (jetAct q' F' R' S' N' (entry P' m') (jetScale q' F' N' m' Pm1))) ≐
          polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' (monus (succ m') one) := by
        ipra_cases (zero_or_succ m') as [hm0, hms] with [pos, hq, hF, hR, hG, hm]
        · have hm0' : _ ⊢[PRAAx] monus m' one ≐ zero :=
            (congrMonus hm0 (.eqRefl one)).eqTrans
              (pc_le_antisymm (monus zero one) zero (Common.monus_le_self zero one) (zero_le _))
          have hD0 : _ ⊢[PRAAx]
              polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' (monus m' one) ≐
              jetZero q' F' N' :=
            (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A') hm0').eqTrans
              (poly_compMod_zero q' F' R' S' N' G' d' _ A')
          have hA0 : _ ⊢[PRAAx] jetAct q' F' R' S' N' (entry P' m') (jetScale q' F' N' m' Pm1) ≐
              jetZero q' F' N' :=
            (jet_act_congr q' F' R' S' N' (.eqRefl _)
              ((jet_scale_congr q' F' N' hm0 (.eqRefl Pm1)).eqTrans
                (pc_jet_scale_zero_scalar q' F' N' Pm1 pos))).eqTrans
              (poly_act_zero_poly q' F' R' S' N' (entry P' m') pos)
          have hsm : _ ⊢[PRAAx] monus (succ m') one ≐ zero :=
            (pc_monus_succ_one m').eqTrans hm0
          exact (poly_mod_congr q' F' R' S' N' G' d'
            ((jet_add_congr q' F' N' hD0 hA0).eqTrans
              (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))).eqTrans
            ((poly_mod_zero q' F' R' S' N' G' d' hq hF hR hG).eqTrans
              ((poly_compMod_zero q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A').eqSymm.eqTrans
                (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A') hsm.eqSymm)))
        · let k1 := pred m'
          have hmk1 : _ ⊢[PRAAx] monus m' one ≐ k1 :=
            (congrMonus hms (.eqRefl one)).eqTrans (pc_monus_succ_one k1)
          have hskN : _ ⊢[PRAAx] lt (succ k1) N' := lt_congr hms (.eqRefl N') hm
          have hkN : _ ⊢[PRAAx] lt k1 N' := lt_of_le_of_lt (le_succ_self k1) hskN
          have hD : _ ⊢[PRAAx]
              polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' (monus m' one) ≐
              polyCompMod q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' k1 :=
            poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A') hmk1
          have hact_d : _ ⊢[PRAAx]
              jetAct q' F' R' S' N' (entry P' m') (jetScale q' F' N' m' Pm1) ≐
              jetAct q' F' R' S' N' (entry (polyDeriv q' F' N' P') k1)
                (polyModPow q' F' R' S' N' G' d' A' k1) :=
            (pc_jet_act_scale q' F' R' S' N' m' (entry P' m') Pm1 pos hF).eqTrans
              (jet_act_congr q' F' R' S' N'
                ((coeff_scale_congr_scalar q' F' (entry P' m') hms).eqTrans
                  ((scalar_right_congr q' F' (succ k1) (entry_congr (.eqRefl P') hms)).eqTrans
                    (poly_deriv_at q' F' N' P' k1 hkN hskN).eqSymm))
                (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') hmk1))
          refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hD hact_d)).eqTrans ?_
          exact (poly_compMod_succ q' F' R' S' N' G' d' (polyDeriv q' F' N' P') A' k1).eqSymm.eqTrans
            (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) (.eqRefl A')
              (hms.eqSymm.eqTrans (pc_monus_succ_one m').eqSymm))
      have hsecond : Δ ⊢[PRAAx]
          jetAdd q' F' N' (polyModMul q' F' R' S' N' G' d' H' Tm)
            (polyModMul q' F' R' S' N' G' d' H' (jetAct q' F' R' S' N' (entry P' m') Tp)) ≐
          polyModMul q' F' R' S' N' G' d' H'
            (polyCompModTaylorQuot q' F' R' S' N' G' d' P' A' H' (succ m')) :=
        (poly_modMul_add_right q' F' R' S' N' G' d' H' Tm _ hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_mod_right q' F' R' S' N' G' d' H' _ hq hF hR hG).eqSymm.eqTrans
            (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl H')
              (poly_compMod_taylorQuot_succ q' F' R' S' N' G' d' P' A' H' m').eqSymm))
      refine (poly_compMod_firstQuot_succ q' F' R' S' N' G' d' P' A' H' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hih hact_ft)).eqTrans ?_
      refine (poly_mod_add_mod q' F' R' S' N' G' d' (jetAdd q' F' N' Dm MulTm)
        (jetAdd q' F' N' ActD MulTp) hq hF hR hG).eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        (pc_jet_add_interchange q' F' N' Dm MulTm ActD MulTp pos)).eqTrans ?_
      refine (pc_poly_mod_add_left q' F' R' S' N' G' d' (jetAdd q' F' N' Dm ActD)
        (jetAdd q' F' N' MulTm MulTp) hq hF hR hG).eqSymm.eqTrans ?_
      exact poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hfirst_lin hsecond)
  exact himp.impE hmN

theorem poly_compMod_taylor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (jetAdd q F N A H) m ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyCompMod q F R S N G d P A m)
          (jetAdd q F N
            (polyModMul q F R S N G d
              (polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one)) H)
            (polyModMul q F R S N G d
              (polyModPow q F R S N G d H two)
              (polyCompModTaylorQuot q F R S N G d P A H m)))) := by
  have h1 := poly_compMod_add_first q F R S N G d P A H m hq hF hR hG h2d
  have h2 := poly_compMod_firstQuot_taylor q F R S N G d P A H m hq hF hR hG h2d hmN
  have hH := (poly_modMul_congr q F R S N G d (.eqRefl H) h2).eqTrans
    ((poly_modMul_mod_right q F R S N G d H _ hq hF hR hG).eqTrans
      ((poly_modMul_add_right q F R S N G d H _ _ hq hF hR hG).eqTrans
        (jet_add_congr q F N
          (poly_modMul_comm q F R S N G d H _ hq hF)
          ((poly_modMul_assoc q F R S N G d H H _ hq hF hR hG h2d).eqSymm.eqTrans
            (poly_modMul_congr q F R S N G d
              (pc_modPow_two_eq_mul_self q F R S N G d H hq hF hR hG).eqSymm (.eqRefl _))))))
  exact h1.eqTrans (poly_mod_congr q F R S N G d (jet_add_congr q F N (.eqRefl _) hH))

theorem poly_compMod_taylor_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P m ≐ P) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (jetAdd q F N A H) m ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyCompMod q F R S N G d P A m)
          (jetAdd q F N
            (polyModMul q F R S N G d
              (polyCompMod q F R S N G d (polyDeriv q F N P) A m) H)
            (polyModMul q F R S N G d
              (polyModPow q F R S N G d H two)
              (polyCompModTaylorQuot q F R S N G d P A H m)))) := by
  have pos := le_trans Common.one_le_two hq
  have htr : Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one) ≐
      polyCompMod q F R S N G d (polyDeriv q F N P) A m :=
    (poly_compMod_stabilize q F R S N G d (polyDeriv q F N P) (monus m one) A m
      hq hF hR hG (poly_deriv_trunc_pred q F N P m pos hP) (Common.monus_le_self m one) hmN).eqSymm
  exact (poly_compMod_taylor q F R S N G d P A H m hq hF hR hG h2d hmN).eqTrans
    (poly_mod_congr q F R S N G d
      (jet_add_congr q F N (.eqRefl _)
        (jet_add_congr q F N
          (poly_modMul_congr q F R S N G d htr (.eqRefl H)) (.eqRefl _))))

theorem poly_compMod_newton_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P A U m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one)) U ≐
      polyMod q F R S N G d (jetUnit q F R S N)) :
    let P0 := polyCompMod q F R S N G d P A m
    let H := polyNeg q F N (polyModMul q F R S N G d U P0)
    Γ ⊢[PRAAx] polyCompMod q F R S N G d P (jetAdd q F N A H) m ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d P0 two)
        (polyModMul q F R S N G d (polyModPow q F R S N G d U two)
          (polyCompModTaylorQuot q F R S N G d P A H m)) := by
  intro P0 H
  have pos := le_trans Common.one_le_two hq
  let P'0 := polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one)
  let M := polyModMul q F R S N G d U P0
  let T := polyCompModTaylorQuot q F R S N G d P A H m
  have hM_red : Γ ⊢[PRAAx] jetScale q F N one M ≐ M := poly_modMul_red q F R S N G d U P0 hq hF hR hG
  have hP0_red : Γ ⊢[PRAAx] jetScale q F N one P0 ≐ P0 := poly_compMod_red q F R S N G d P A m hq hF hR hG
  have hlin : Γ ⊢[PRAAx] polyModMul q F R S N G d P'0 H ≐ polyNeg q F N P0 := by
    refine (poly_modMul_neg_right q F R S N G d P'0 M hq hF hR hG hM_red).eqTrans ?_
    refine poly_neg_congr q F N ?_
    refine (poly_modMul_assoc q F R S N G d P'0 U P0 hq hF hR hG h2d).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N G d hinv (.eqRefl P0)).eqTrans ?_
    refine (poly_modMul_mod_left q F R S N G d (jetUnit q F R S N) P0 hq hF hR hG).eqTrans ?_
    exact (poly_modMul_unit_left q F R S N G d P0 hq hF hR hG hd).eqTrans
      (poly_compMod_mod_self q F R S N G d P A m hq hF hR hG)
  have hquad_H : Γ ⊢[PRAAx] polyModPow q F R S N G d H two ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d P0 two) (polyModPow q F R S N G d U two) := by
    refine (pc_modPow_two_eq_mul_self q F R S N G d H hq hF hR hG).eqTrans ?_
    refine (poly_modMul_neg_left q F R S N G d M (polyNeg q F N M) hq hF hR hG hM_red).eqTrans ?_
    refine (poly_neg_congr q F N (poly_modMul_neg_right q F R S N G d M M hq hF hR hG hM_red)).eqTrans ?_
    refine (poly_neg_neg q F N (polyModMul q F R S N G d M M) pos
      (poly_modMul_red q F R S N G d M M hq hF hR hG)).eqTrans ?_
    refine (poly_modMul_congr q F R S N G d
      (poly_modMul_comm q F R S N G d U P0 hq hF) (.eqRefl M)).eqTrans ?_
    refine (poly_modMul_assoc q F R S N G d P0 U M hq hF hR hG h2d).eqTrans ?_
    refine (poly_modMul_congr q F R S N G d (.eqRefl P0)
      ((poly_modMul_assoc q F R S N G d U U P0 hq hF hR hG h2d).eqSymm.eqTrans
        (poly_modMul_comm q F R S N G d (polyModMul q F R S N G d U U) P0 hq hF))).eqTrans ?_
    refine (poly_modMul_assoc q F R S N G d P0 P0 (polyModMul q F R S N G d U U) hq hF hR hG h2d).eqSymm.eqTrans ?_
    exact poly_modMul_congr q F R S N G d
      (pc_modPow_two_eq_mul_self q F R S N G d P0 hq hF hR hG).eqSymm
      (pc_modPow_two_eq_mul_self q F R S N G d U hq hF hR hG).eqSymm
  let R2 := polyModMul q F R S N G d (polyModPow q F R S N G d P0 two)
    (polyModMul q F R S N G d (polyModPow q F R S N G d U two) T)
  have hrem : Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModPow q F R S N G d H two) T ≐ R2 :=
    (poly_modMul_congr q F R S N G d hquad_H (.eqRefl T)).eqTrans
      (poly_modMul_assoc q F R S N G d _ _ T hq hF hR hG h2d)
  have hR2_red : Γ ⊢[PRAAx] jetScale q F N one R2 ≐ R2 := poly_modMul_red q F R S N G d _ _ hq hF hR hG
  have hsum : Γ ⊢[PRAAx] jetAdd q F N P0
      (jetAdd q F N (polyModMul q F R S N G d P'0 H) (polyModMul q F R S N G d (polyModPow q F R S N G d H two) T)) ≐ R2 :=
    (jet_add_congr q F N (.eqRefl P0) (jet_add_congr q F N hlin hrem)).eqTrans
      ((jet_add_assoc q F N P0 (polyNeg q F N P0) R2 pos).eqSymm.eqTrans
        ((jet_add_congr q F N (poly_add_neg q F N P0 pos hP0_red) (.eqRefl R2)).eqTrans
          (poly_zero_add q F N R2 pos hR2_red)))
  exact (poly_compMod_taylor q F R S N G d P A H m hq hF hR hG h2d hmN).eqTrans
    ((poly_mod_congr q F R S N G d hsum).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d R2 hq hF hR hG
        (poly_modMul_trunc q F R S N G d _ _ hq hF hR hG)))

/-! ## Section 3: Root Evaluation, Factor Projection & `jetMap` Naturality -/

theorem poly_eval_compMod_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyCompMod q F R S N G d P A m) ≐
      towerEval q F R S (towerEval q F R S X N A) m P := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_towerEval, subst_polyCompMod]
  · exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) (poly_compMod_zero q F R S N G d P A)).eqTrans
      ((poly_eval_zero q F R S X N hq hF hR).eqTrans
        (tower_eval_zero q F R S (towerEval q F R S X N A) P).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hA, hroot] using
      [subst_towerEval, subst_polyCompMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, X, N, G, d, P, A]
    let Cm := polyCompMod q' F' R' S' N' G' d' P' A' m'
    let Am := polyModPow q' F' R' S' N' G' d' A' m'
    let Tm := jetAct q' F' R' S' N' (entry P' m') Am
    have hred : Δ ⊢[PRAAx] jetScale q' F' N' one (jetAdd q' F' N' Cm Tm) ≐ jetAdd q' F' N' Cm Tm :=
      poly_add_red q' F' N' Cm Tm pos
        (poly_compMod_red q' F' R' S' N' G' d' P' A' m' hq hF hR hG)
        (poly_act_red q' F' R' S' N' (entry P' m') Am pos)
    have hpow_eval := poly_eval_modPow_of_root q' F' R' S' X' N' G' d' A' m'
      hq hF hR hG hd h2d hA hroot
    have htm_eval : Δ ⊢[PRAAx] towerEval q' F' R' S' X' N' Tm ≐
        coeffMul q' F' R' S' (coeffPower q' F' R' S' (towerEval q' F' R' S' X' N' A') m') (entry P' m') :=
      (poly_eval_act q' F' R' S' X' N' (entry P' m') Am hq hF hR).eqTrans
        ((mul_pair_congr q' F' R' S' (.eqRefl _) hpow_eval).eqTrans
          (coeff_mul_comm q' F' R' S' (entry P' m') _ pos hF))
    refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
      (poly_compMod_succ q' F' R' S' N' G' d' P' A' m')).eqTrans ?_
    refine (poly_eval_mod_of_root q' F' R' S' X' N' G' d' _ hq hF hR hG hred hroot).eqTrans ?_
    refine (tower_eval_add q' F' R' S' X' N' Cm Tm pos).eqTrans ?_
    exact (sum_congr q' F' ih htm_eval).eqTrans
      (tower_eval_succ q' F' R' S' (towerEval q' F' R' S' X' N' A') m' P').eqSymm

theorem poly_compMod_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH Fpoly A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyCompMod q F R S N Pmod dP Fpoly A m) ≐
      polyCompMod q F R S N G dG Fpoly A m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyMod, subst_polyCompMod]
  · exact (poly_mod_congr q F R S N G dG (poly_compMod_zero q F R S N Pmod dP Fpoly A)).eqTrans
      ((poly_mod_zero q F R S N G dG hq hF hR hG).eqTrans
        (poly_compMod_zero q F R S N G dG Fpoly A).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hP, hG, hH, hdeg, hfac, h2P] using
      [subst_polyMod, subst_polyCompMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, Pmod, G, H, dP, dG, dH, Fpoly, A]
    refine (poly_mod_congr q' F' R' S' N' G' dG'
      (poly_compMod_succ q' F' R' S' N' Pmod' dP' Fpoly' A' m')).eqTrans ?_
    refine (poly_mod_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' _
      hq hF hR hP hG hH hdeg hfac).eqTrans ?_
    refine (poly_mod_add q' F' R' S' N' G' dG' _ _ hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q' F' N' ih
      ((poly_mod_act q' F' R' S' N' G' dG' (entry Fpoly' m') _ hq hF hR hG).eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl _)
          (poly_modPow_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' A' m'
            hq hF hR hP hG hH hdeg hfac h2P)))).eqTrans ?_
    refine (poly_mod_eq_self_of_trunc q' F' R' S' N' G' dG' _ hq hF hR hG
      (poly_trunc_add q' F' N' _ _ dG' pos
        (poly_compMod_trunc q' F' R' S' N' G' dG' Fpoly' A' m' hq hF hR hG)
        (poly_trunc_act q' F' R' S' N' (entry Fpoly' m') _ dG' pos
          (poly_modPow_trunc q' F' R' S' N' G' dG' A' m' hq hF hR hG)))).eqSymm.eqTrans ?_
    exact (poly_compMod_succ q' F' R' S' N' G' dG' Fpoly' A' m').eqSymm

theorem jet_map_polyCompMod [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P A m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d)
    (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCompMod q₁ F₁ R₁ S₁ N G d P A m) ≐
      polyCompMod q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x P) (jetMap φ N x A) m := by
  have himp : Γ ⊢[PRAAx] le m N ⟶
      jetMap φ N x (polyCompMod q₁ F₁ R₁ S₁ N G d P A m) ≐
        polyCompMod q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x P) (jetMap φ N x A) m := by
    ipra_induct m using [subst_jetMap, subst_polyCompMod]
    · ipra_enter [_h0] with [hφ] using [subst_jetMap, subst_polyCompMod]
      exact (jet_map_congr φ N x (poly_compMod_zero q₁ F₁ R₁ S₁ N G d P A)).eqTrans
        ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
          (poly_compMod_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
            (jetMap φ N x P) (jetMap φ N x A)).eqSymm)
    · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompMod]
      ipra_enter [hm] with [ih, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompMod]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, P, A]
      have hih := ih.impE (le_trans (le_succ_self m') hm)
      refine (jet_map_congr φ N' x' (poly_compMod_succ q₁' F₁' R₁' S₁' N' G' d' P' A' m')).eqTrans ?_
      refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
      refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
          (jet_add_congr q₂' F₂' N' hih
            ((pc_jet_map_act φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' (entry P' m') _ hφ).eqTrans
              (jet_act_congr q₂' F₂' R₂' S₂' N'
                (jet_map_at φ N' x' P' m' hm).eqSymm
                (jet_map_polyModPow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' A' m'
                  hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)))))).eqTrans ?_
      exact (poly_compMod_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        (jetMap φ N' x' P') (jetMap φ N' x' A') m').eqSymm
  exact himp.impE hmN

theorem jet_map_polyCompModFirstQuot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P A H m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d)
    (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCompModFirstQuot q₁ F₁ R₁ S₁ N G d P A H m) ≐
      polyCompModFirstQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H) m := by
  have himp : Γ ⊢[PRAAx] le m N ⟶
      jetMap φ N x (polyCompModFirstQuot q₁ F₁ R₁ S₁ N G d P A H m) ≐
        polyCompModFirstQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H) m := by
    ipra_induct m using [subst_jetMap, subst_polyCompModFirstQuot]
    · ipra_enter [_h0] with [hφ] using [subst_jetMap, subst_polyCompModFirstQuot]
      exact (jet_map_congr φ N x (poly_compMod_firstQuot_zero q₁ F₁ R₁ S₁ N G d P A H)).eqTrans
        ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
          (poly_compMod_firstQuot_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
            (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H)).eqSymm)
    · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompModFirstQuot]
      ipra_enter [hm] with [ih, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompModFirstQuot]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, P, A, H]
      have hih := ih.impE (le_trans (le_succ_self m') hm)
      refine (jet_map_congr φ N' x' (poly_compMod_firstQuot_succ q₁' F₁' R₁' S₁' N' G' d' P' A' H' m')).eqTrans ?_
      refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
      refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
          (jet_add_congr q₂' F₂' N' hih
            ((pc_jet_map_act φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' (entry P' m') _ hφ).eqTrans
              (jet_act_congr q₂' F₂' R₂' S₂' N'
                (jet_map_at φ N' x' P' m' hm).eqSymm
                (jet_map_polyModPowFirstQuot φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' A' H' m'
                  hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)))))).eqTrans ?_
      exact (poly_compMod_firstQuot_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        (jetMap φ N' x' P') (jetMap φ N' x' A') (jetMap φ N' x' H') m').eqSymm
  exact himp.impE hmN

theorem jet_map_polyCompModTaylorQuot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P A H m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d)
    (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCompModTaylorQuot q₁ F₁ R₁ S₁ N G d P A H m) ≐
      polyCompModTaylorQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H) m := by
  have himp : Γ ⊢[PRAAx] le m N ⟶
      jetMap φ N x (polyCompModTaylorQuot q₁ F₁ R₁ S₁ N G d P A H m) ≐
        polyCompModTaylorQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H) m := by
    ipra_induct m using [subst_jetMap, subst_polyCompModTaylorQuot]
    · ipra_enter [_h0] with [hφ] using [subst_jetMap, subst_polyCompModTaylorQuot]
      exact (jet_map_congr φ N x (poly_compMod_taylorQuot_zero q₁ F₁ R₁ S₁ N G d P A H)).eqTrans
        ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
          (poly_compMod_taylorQuot_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
            (jetMap φ N x P) (jetMap φ N x A) (jetMap φ N x H)).eqSymm)
    · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompModTaylorQuot]
      ipra_enter [hm] with [ih, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
        [subst_jetMap, subst_polyCompModTaylorQuot]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, P, A, H]
      have hih := ih.impE (le_trans (le_succ_self m') hm)
      refine (jet_map_congr φ N' x' (poly_compMod_taylorQuot_succ q₁' F₁' R₁' S₁' N' G' d' P' A' H' m')).eqTrans ?_
      refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
      refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
          (jet_add_congr q₂' F₂' N' hih
            ((pc_jet_map_act φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' (entry P' m') _ hφ).eqTrans
              (jet_act_congr q₂' F₂' R₂' S₂' N'
                (jet_map_at φ N' x' P' m' hm).eqSymm
                (jet_map_polyModPowTaylorQuot φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' A' H' m'
                  hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)))))).eqTrans ?_
      exact (poly_compMod_taylorQuot_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        (jetMap φ N' x' P') (jetMap φ N' x' A') (jetMap φ N' x' H') m').eqSymm
  exact himp.impE hmN

end LeanProofs.IPRA.Algebra.FiniteSeries
