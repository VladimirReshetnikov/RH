import IPRADerivations.Algebra.FiniteSeries.PolyHenselRootLift

/-!
# Constructive Ramified Tower Algebra `(R[T] / (T^N)) / (f_0(T)^D - z · U_0(T))`

Foundational ramified tower structure, Hensel root lift, ring embedding, and
Nakayama decoder (right inverse `Φ ∘ Ψ = id`) for the monic ramified tower quotient ring
$$\mathcal{A} = \bigl(R[T]/(T^N)\bigr) / \bigl(f_0(T)^D - z \cdot U_0(T)\bigr) \;\cong\; E[X]/(X^D - z \cdot U_0), \qquad E = R[T]/(f_0(T)), \quad X = f_0(T),$$
over `[Coefficients]`, `[ModularCoefficients]`, and `[UnitalCoefficients]` with any
nilpotent scalar $z \in R$ ($z^k = 0$), monic $f_0$ of degree $a \ge 1$, ramification
index $D \ge 1$, total degree $d = a \cdot D$, and $2d + (a + 1) \le N$, with zero
`GRH` dependencies. Sharp general injectivity, the two-sided isomorphism (`Ψ ∘ Φ = id`),
ring laws, residue projection, ramified kernel lift, `jetMap` naturality, and root
evaluation transport continue in `PolyRamifiedTowerIso`.

## Main Definitions & Theorems
- **Section 1 (Ramified Modulus, Parameter Powers, Hensel Root Lift & Ring Embedding)**:
  `polyRamifiedMod`, `poly_ramifiedMod_monic`, `poly_ramified_param_pow_lt`,
  `poly_ramified_param_pow_top`, `poly_ramified_param_nilpotent`, `polyRamifiedIndet`,
  `poly_ramified_inv_witness_of_mod_z`, `poly_ramified_root_lift`,
  `poly_ramified_root_unique`, `polyTowerEmbed`, `poly_towerEmbed_mod_f0`,
  `poly_towerEmbed_mul`.
- **Section 2 (Vectors, Basis Encoder $\Phi$, Recentering Sweep & Nakayama Decoder $\Psi$)**:
  `polyTowerVecZero`, `polyTowerVecAdd`, `polyTowerVecSub`, `polyTowerVecAct`,
  `polyTowerVecSingle`, `polyTowerVecMap`, `polyTowerEncode`, `polyTowerStepDigit`,
  `polyTowerStepNext`, `poly_towerStep_decomp`, `polyTowerSweepRem`, `polyTowerSweepVec`,
  `poly_towerSweep_decomp`, `polyTowerDecode`, `poly_towerDecode_digits_trunc`,
  `poly_towerEncode_decode`, `poly_towerDecode_zero`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Private Helpers -/

omit [Coefficients] in
private theorem prt_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem prt_monus_succ_one (m : PTm n) :
    Γ ⊢[PRAAx] monus (succ m) one ≐ m :=
  Common.monus_of_eq ((succ_add zero m).eqTrans (congrSucc (zero_add m))).eqSymm

omit [Coefficients] in
private theorem prt_mul_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  ipra_ring

omit [Coefficients] in
private theorem prt_mul_le_succ (a b : PTm n) :
    Γ ⊢[PRAAx] le (a * b) (a * succ b) :=
  le_congr (.eqRefl _) (prt_mul_succ_right a b).eqSymm (le_add_right (a * b) a)

omit [Coefficients] in
private theorem prt_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (prt_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

omit [Coefficients] in
private theorem prt_mul_le_self_left (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a * b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a * one ≐ a) (.eqRefl (a * b))
    (prt_mul_le_mul_left a one b hb)

omit [Coefficients] in
private theorem prt_lt_pred_of_lt (m D : PTm n) (hm : Γ ⊢[PRAAx] lt m D) :
    Γ ⊢[PRAAx] m + monus D (succ m) ≐ pred D := by
  have hsum : Γ ⊢[PRAAx] succ (m + monus D (succ m)) ≐ D :=
    (succ_add m (monus D (succ m))).eqSymm.eqTrans (prt_add_monus (succ m) D hm)
  exact (pred_succ (m + monus D (succ m))).eqSymm.eqTrans (congrPred hsum)

omit [Coefficients] in
private theorem prt_add_monus_split (k j D : PTm n)
    (hkj : Γ ⊢[PRAAx] le k j) (hkD : Γ ⊢[PRAAx] le k D) :
    Γ ⊢[PRAAx] j + monus D k ≐ D + monus j k := by
  have hj := prt_add_monus k j hkj
  have hD := prt_add_monus k D hkD
  have h1 : Γ ⊢[PRAAx] j + monus D k ≐ (k + monus j k) + monus D k :=
    congrAdd hj.eqSymm (.eqRefl _)
  have h2 : Γ ⊢[PRAAx] (k + monus j k) + monus D k ≐ (k + monus D k) + monus j k := by
    ipra_ring
  exact h1.eqTrans (h2.eqTrans (congrAdd hD (.eqRefl _)))

omit [Coefficients] in
private theorem prt_le_two_mul_of_add_one (d c N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + c) N) :
    Γ ⊢[PRAAx] le (two * d) N :=
  le_trans (le_add_right (two * d) c) h

omit [Coefficients] in
private theorem prt_lt_of_two_mul_add_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] (d + one) + d ≐ two * d + one)
    (le_add_right (d + one) d)) h

omit [Coefficients] in
private theorem prt_le_two_mul_one_of_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (two * d + one) N :=
  le_trans (le_congr (.eqRefl (two * d + one))
    (by ipra_ring : Γ ⊢[PRAAx] (two * d + one) + a ≐ two * d + succ a)
    (le_add_right (two * d + one) a)) h

omit [Coefficients] in
private theorem prt_le_two_mul_add_of_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (two * d + a) N :=
  le_trans (le_congr (.eqRefl (two * d + a)) (add_succ (two * d) a).eqSymm
    (le_succ_self (two * d + a))) h

omit [Coefficients] in
private theorem prt_le_succ_of_two_mul_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (succ a) N :=
  le_trans (le_add_left (succ a) (two * d)) h

omit [Coefficients] in
private theorem prt_le_add_one_of_le (a d : PTm n) (h : Γ ⊢[PRAAx] le a d) :
    Γ ⊢[PRAAx] le (succ a) (d + one) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a + one ≐ succ a) (.eqRefl (d + one))
    (add_le_add_right one h)

omit [Coefficients] in
private theorem prt_le_two_mul_add_two_mul_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] le ((d + zero) + (d + one)) N :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] two * d + one ≐ (d + zero) + (d + one)) (.eqRefl N) h

omit [Coefficients] in
private theorem prt_le_monus_of_add_eq (a b d : PTm n) (h : Γ ⊢[PRAAx] a + b ≐ d) :
    Γ ⊢[PRAAx] le b d :=
  le_congr (.eqRefl b) h (le_add_left b a)

omit [Coefficients] in
private theorem prt_succ_mul_le_mul_of_lt (a m D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hm : Γ ⊢[PRAAx] lt m D) :
    Γ ⊢[PRAAx] le (succ (a * m)) (a * D) :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] a * m + one ≐ succ (a * m))
    (prt_mul_succ_right a m).eqSymm (add_le_add_left (a * m) ha))
    (prt_mul_le_mul_left a (succ m) D hm)

private theorem prt_unit_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  jet_unit_one q F R S N hq hF hR

private theorem prt_jet_scale_zero_scalar [ModularCoefficients]
    (q F N A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N zero A pos) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [pos] using [subst_jetScale, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_at q' F' N' zero A' i hi).eqTrans
    ((coeff_scale_zero q' F' (entry A' i) pos).eqTrans (jet_zero_at q' F' N' i hi).eqSymm)

private theorem prt_jet_act_scale_out [ModularCoefficients]
    (q F R S N a c A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F a c) A ≐
      jetScale q F N a (jetAct q F R S N c A) := by
  refine sequence_congr_bounded jetActBody jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [pos] using [subst_jetActData, subst_coeffScale, subst_jetScaleData, subst_jetAct]
  ipra_scope i sh Δ shifting [q, F, R, S, N, a, c, A]
  exact (jet_act_body q' F' R' S' (coeffScale q' F' a' c') A' i).eqTrans
    ((coeff_scalar_left q' F' R' S' a' c' (entry A' i) pos).eqTrans
      ((scalar_right_congr q' F' a' (jet_act_at q' F' R' S' N' c' A' i hi).eqSymm).eqTrans
        (jet_scale_body q' F' a' (jetAct q' F' R' S' N' c' A') i).eqSymm))

private theorem prt_jet_act_scale_one_coeff [ModularCoefficients]
    (q F R S N c A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F one c) A ≐ jetAct q F R S N c A :=
  (prt_jet_act_scale_out q F R S N one c A pos).eqTrans (poly_act_red q F R S N c A pos)

private theorem prt_jet_add_interchange (q F N A B C D : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N A B) (jetAdd q F N C D) ≐
      jetAdd q F N (jetAdd q F N A C) (jetAdd q F N B D) :=
  (jet_add_assoc q F N A B (jetAdd q F N C D) pos).eqTrans
    ((jet_add_congr q F N (.eqRefl A)
      ((jet_add_assoc q F N B C D pos).eqSymm.eqTrans
        ((jet_add_congr q F N (jet_add_comm q F N B C) (.eqRefl D)).eqTrans
          (jet_add_assoc q F N C B D pos)))).eqTrans
      (jet_add_assoc q F N A C (jetAdd q F N B D) pos).eqSymm)

private theorem prt_jet_sub_interchange [ModularCoefficients]
    (q F N A B C D : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (polySub q F N A B) (polySub q F N C D) ≐
      polySub q F N (jetAdd q F N A C) (jetAdd q F N B D) :=
  (prt_jet_add_interchange q F N A (polyNeg q F N B) C (polyNeg q F N D) pos).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_neg_add q F N B D pos).eqSymm)

private theorem prt_eq_of_sub_zero [ModularCoefficients]
    (q F N A B : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hsub : Γ ⊢[PRAAx] polySub q F N A B ≐ jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ B :=
  poly_eq_of_sub_zero q F N A B pos hA hB hsub

private theorem prt_modQuot_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModQuot q F R S N G d (jetZero q F N) ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hQ0 : Γ ⊢[PRAAx] polyTrunc q F N (jetZero q F N) (monus N d) ≐ jetZero q F N :=
    poly_trunc_zero q F N (monus N d) pos
  have hR0 : Γ ⊢[PRAAx] polyTrunc q F N (jetZero q F N) d ≐ jetZero q F N :=
    poly_trunc_zero q F N d pos
  have hzero_mul : Γ ⊢[PRAAx] jetMul q F R S N (jetZero q F N) G ≐ jetZero q F N :=
    (jet_mul_comm q F R S N (jetZero q F N) G pos hF).eqTrans (jet_mul_zero q F R S N G)
  have hEq : Γ ⊢[PRAAx] jetScale q F N one (jetZero q F N) ≐
      jetAdd q F N (jetMul q F R S N (jetZero q F N) G) (jetZero q F N) :=
    (poly_zero_red q F N).eqTrans
      ((poly_zero_add q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
        (jet_add_congr q F N hzero_mul.eqSymm (.eqRefl _)))
  exact (poly_mod_unique q F R S N G (jetZero q F N) (jetZero q F N) d (jetZero q F N)
    hq hF hR hG hQ0 hR0 hEq).andE₁

private theorem prt_modMul_act_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetAct q F R S N z B) ≐
      jetAct q F R S N z (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (jetAct q F R S N z B) hq hF).eqTrans
    ((poly_modMul_act_left q F R S N G d z B A hq hF hR hG).eqTrans
      (jet_act_congr q F R S N (.eqRefl z) (poly_modMul_comm q F R S N G d B A hq hF)))

private theorem prt_modMul_assoc_swap12 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polyModMul q F R S N G d B C) ≐
      polyModMul q F R S N G d B (polyModMul q F R S N G d A C) :=
  (poly_modMul_assoc q F R S N G d A B C hq hF hR hG h2d).eqSymm.eqTrans
    ((poly_modMul_congr q F R S N G d (poly_modMul_comm q F R S N G d A B hq hF) (.eqRefl C)).eqTrans
      (poly_modMul_assoc q F R S N G d B A C hq hF hR hG h2d))

private theorem prt_modPow_mul_exp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (m * k) ≐
      polyModPow q F R S N G d (polyModPow q F R S N G d A m) k := by
  ipra_induct k using [subst_polyModPow]
  · refine (poly_modPow_congr q F R S N G d (.eqRefl A)
      (by ipra_ring : Γ ⊢[PRAAx] m * zero ≐ zero)).eqTrans ?_
    exact (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd).eqTrans
      (poly_modPow_zero_of_one q F R S N G d (polyModPow q F R S N G d A m) hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d] using [subst_polyModPow]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, A, m]
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (prt_mul_succ_right m' k')).eqTrans ?_
    refine (poly_modPow_add q' F' R' S' N' G' d' A' (m' * k') m' hq hF hR hG hd h2d).eqTrans ?_
    exact (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
      (poly_modPow_succ q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' A' m') k').eqSymm

theorem jet_map_jetAct
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N z A : PTm n)
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetAct q₁ F₁ R₁ S₁ N z A) ≐
      jetAct q₂ F₂ R₂ S₂ N (inst2 φ z x) (jetMap φ N x A) := by
  refine sequence_congr_bounded (jetMapBody φ) jetActBody _ _ _ ?_
  ipra_enter [hi] with [hφ] using
    [subst_coeffHom, subst_jetAct, subst_jetActData, subst_jetMap, subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [q1 := q₁, F1 := F₁, R1 := R₁, S1 := S₁,
    q2 := q₂, F2 := F₂, R2 := R₂, S2 := S₂, x1 := x, N1 := N, z1 := z, A1 := A]
  refine (jet_map_body φ x1 (jetAct q1 F1 R1 S1 N1 z1 A1) i).eqTrans ?_
  refine (congrInst2 φ (jet_act_at q1 F1 R1 S1 N1 z1 A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_mul φ q1 F1 R1 S1 q2 F2 R2 S2 x1 z1 (entry A1 i) hφ).eqTrans ?_
  exact (mul_pair_congr q2 F2 R2 S2 (.eqRefl (inst2 φ z1 x1))
      (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans
    (jet_act_body q2 F2 R2 S2 (inst2 φ z1 x1) (jetMap φ N1 x1 A1) i).eqSymm

/-! ## Section 1: Ramified Modulus, Parameter Powers, Hensel Root Lift & Ring Embedding -/

/-- Modulus polynomial `f0(T)^D - z · U0(T)` in `R[T]/(T^N)`. -/
def polyRamifiedMod (q F R S N f0 D z U0 : PTm n) : PTm n :=
  polySub q F N (jetPower q F R S N f0 D) (jetAct q F R S N z U0)
omit [Coefficients] in
ipra_subst polyRamifiedMod [subst_polySub, subst_jetPower, subst_jetAct]

theorem poly_ramifiedMod_congr (q F R S N : PTm n) {f0 f0' D D' z z' U0 U0' : PTm n}
    (hf0 : Γ ⊢[PRAAx] f0 ≐ f0') (hD : Γ ⊢[PRAAx] D ≐ D')
    (hz : Γ ⊢[PRAAx] z ≐ z') (hU0 : Γ ⊢[PRAAx] U0 ≐ U0') :
    Γ ⊢[PRAAx] polyRamifiedMod q F R S N f0 D z U0 ≐
      polyRamifiedMod q F R S N f0' D' z' U0' :=
  poly_sub_congr q F N (poly_power_congr q F R S N hf0 hD) (jet_act_congr q F R S N hz hU0)

/-- When the perturbation `z = 0`, `polyRamifiedMod` collapses to `f0(T)^D`. -/
theorem poly_ramifiedMod_zero_pert [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 D a z U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0_tr : Γ ⊢[PRAAx] polyTrunc q F N f0 (succ a) ≐ f0)
    (hz : Γ ⊢[PRAAx] z ≐ coeffZero q F) :
    Γ ⊢[PRAAx] polyRamifiedMod q F R S N f0 D z U0 ≐ jetPower q F R S N f0 D := by
  have pos := le_trans Common.one_le_two hq
  have hpow_tr := poly_trunc_power_succ q F R S N f0 a D hq hF hR hf0_tr
  have hpow_red := poly_red_of_trunc q F N (jetPower q F R S N f0 D) (succ (a * D)) pos hpow_tr
  have hact0 : Γ ⊢[PRAAx] jetAct q F R S N z U0 ≐ jetZero q F N :=
    (jet_act_congr q F R S N hz (.eqRefl U0)).eqTrans (poly_act_zero_coeff q F R S N U0)
  exact (poly_sub_congr q F N (.eqRefl _) hact0).eqTrans
    (poly_sub_zero q F N (jetPower q F R S N f0 D) pos hpow_red)

/-- `f0(T)^D - z · U0(T)` is monic of degree `a * D` when `f0` is monic of degree `a`,
`1 ≤ D`, `a * D < N`, and `deg U0 < a * D`. -/
theorem poly_ramifiedMod_monic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (_hD : Γ ⊢[PRAAx] le one D)
    (hdeg : Γ ⊢[PRAAx] lt (a * D) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0) :
    Γ ⊢[PRAAx] polyMonic q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) := by
  have pos := le_trans Common.one_le_two hq
  have hN : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have hpow : Γ ⊢[PRAAx] polyMonic q F R S N (jetPower q F R S N f0 D) (a * D) :=
    poly_monic_power q F R S N f0 a D hq hF hR hN hf0 hdeg
  have hact_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z U0) (a * D) ≐
      jetAct q F R S N z U0 :=
    poly_trunc_act q F R S N z U0 (a * D) pos hU0
  have hact_succ : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z U0) (succ (a * D)) ≐
      jetAct q F R S N z U0 :=
    poly_trunc_mono q F N _ (a * D) (succ (a * D)) pos hact_tr (le_succ_self (a * D))
  have hG_tr : Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedMod q F R S N f0 D z U0) (succ (a * D)) ≐
      polyRamifiedMod q F R S N f0 D z U0 :=
    poly_trunc_sub q F N _ _ (succ (a * D)) pos hpow.andE₂.andE₁ hact_succ
  have hact_lead0 : Γ ⊢[PRAAx] entry (jetAct q F R S N z U0) (a * D) ≐ coeffZero q F :=
    poly_entry_zero_of_trunc q F N _ (a * D) (a * D) pos hact_tr hdeg (le_refl (a * D))
  have hneg_lead0 : Γ ⊢[PRAAx] entry (polyNeg q F N (jetAct q F R S N z U0)) (a * D) ≐
      coeffZero q F :=
    (poly_neg_at q F N _ (a * D) hdeg).eqTrans
      ((scalar_right_congr q F (pred q) hact_lead0).eqTrans (scalar_zero_vec q F (pred q)))
  have hunit_red : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
    coeff_unit_one q F R S hq hF hR
  have hG_lead : Γ ⊢[PRAAx] entry (polyRamifiedMod q F R S N f0 D z U0) (a * D) ≐
      coeffUnit q F R S :=
    (jet_add_at q F N _ _ (a * D) hdeg).eqTrans
      ((sum_congr q F hpow.andE₂.andE₂ hneg_lead0).eqTrans
        (coeff_add_zero_of_red q F (coeffUnit q F R S) pos hunit_red))
  exact .andI hdeg (.andI hG_tr hG_lead)

theorem poly_modPow_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAct q F R S N z A) k ≐
      jetAct q F R S N (coeffPower q F R S z k) (polyModPow q F R S N G d A k) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_polyModPow, subst_jetAct, subst_coeffPower]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine (poly_red_of_trunc q F N (jetUnit q F R S N) one pos
      (poly_trunc_unit q F R S N one hq hF hR (le_refl one))).eqSymm.eqTrans ?_
    refine (poly_act_unit_coeff q F R S N (jetUnit q F R S N) hq hF hR).eqSymm.eqTrans ?_
    exact jet_act_congr q F R S N (coeff_power_zero q F R S z).eqSymm
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyModPow, subst_jetAct, subst_coeffPower]
    ipra_scope m sh Δ shifting [q, F, R, S, N, G, d, z, A]
    let Pm := polyModPow q' F' R' S' N' G' d' A' m
    refine (poly_modPow_succ q' F' R' S' N' G' d' _ m).eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_act_left q' F' R' S' N' G' d' (coeffPower q' F' R' S' z' m) Pm _
      hq hF hR hG).eqTrans ?_
    refine (jet_act_congr q' F' R' S' N' (.eqRefl _)
      (prt_modMul_act_right q' F' R' S' N' G' d' z' Pm A' hq hF hR hG)).eqTrans ?_
    refine (jet_act_pair q' F' R' S' N' (coeffPower q' F' R' S' z' m) z' _ hq hF hR).eqTrans ?_
    exact jet_act_congr q' F' R' S' N'
      (coeff_power_succ q' F' R' S' z' m).eqSymm
      (poly_modPow_succ q' F' R' S' N' G' d' A' m).eqSymm

/-- For `m < D`, `f0(T)^m (mod G)` stays unreduced inside `R[T]/(T^N)` as `jetPower f0 m`. -/
theorem poly_ramified_param_pow_lt [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hm : Γ ⊢[PRAAx] lt m D) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) f0 m ≐ jetPower q F R S N f0 m := by
  intro G
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prt_mul_le_self_left a D hD)
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prt_lt_of_two_mul_add_one (a * D) N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G (a * D) :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have himp : Γ ⊢[PRAAx] lt m D ⟶
      polyModPow q F R S N G (a * D) f0 m ≐ jetPower q F R S N f0 m := by
    ipra_induct m using [subst_polyModPow, subst_jetPower]
    · ipra_enter [_h0] with [hq, hF, hR, hG, hd] using [subst_polyModPow, subst_jetPower]
      exact (poly_modPow_zero_of_one q F R S N G (a * D) f0 hq hF hR hG hd).eqTrans
        (jet_power_zero q F R S N f0).eqSymm
    · ipra_step [ih] with [pos, hq, hF, hR, hf0, ha, hD, hU0, hN, hG] using [subst_polyModPow, subst_jetPower]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hf0, ha, hD, hU0, hN, hG] using [subst_polyModPow, subst_jetPower]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, f0, a, D, z, U0, G]
      have hprev := ih.impE (le_trans (le_succ_self (succ m')) hm')
      have hd' : Δ ⊢[PRAAx] le a' (a' * D') := prt_mul_le_self_left a' D' hD
      have hsm_le : Δ ⊢[PRAAx] le (succ (a' * m')) (a' * D') :=
        prt_succ_mul_le_mul_of_lt a' m' D' ha (le_trans (le_succ_self (succ m')) hm')
      have hssm_le : Δ ⊢[PRAAx] le (succ (a' * succ m')) (a' * D') :=
        prt_succ_mul_le_mul_of_lt a' (succ m') D' ha hm'
      have hPm_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' f0' m') (a' * D' + zero) ≐
          jetPower q' F' R' S' N' f0' m' :=
        (poly_trunc_congr q' F' N' (.eqRefl _) (add_zero (a' * D'))).eqTrans
          (poly_trunc_mono q' F' N' _ (succ (a' * m')) (a' * D') pos
            (poly_trunc_power_succ q' F' R' S' N' f0' a' m' hq hF hR hf0.andE₂.andE₁) hsm_le)
      have hf0_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' f0' (a' * D' + one) ≐ f0' :=
        poly_trunc_mono q' F' N' f0' (succ a') (a' * D' + one) pos hf0.andE₂.andE₁
          (prt_le_add_one_of_le a' (a' * D') hd')
      have hdeg_sum : Δ ⊢[PRAAx] le ((a' * D' + zero) + (a' * D' + one)) N' :=
        prt_le_two_mul_add_two_mul_one (a' * D') N' hN
      have hmod_mul := poly_mod_mul_eq_modMul q' F' R' S' N' G' (a' * D')
        (jetPower q' F' R' S' N' f0' m') f0' zero one hq hF hR hG hPm_tr hf0_tr hdeg_sum
      have hpow_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' f0' (succ m')) (a' * D') ≐
          jetPower q' F' R' S' N' f0' (succ m') :=
        poly_trunc_mono q' F' N' _ (succ (a' * succ m')) (a' * D') pos
          (poly_trunc_power_succ q' F' R' S' N' f0' a' (succ m') hq hF hR hf0.andE₂.andE₁) hssm_le
      refine (poly_modPow_succ q' F' R' S' N' G' (a' * D') f0' m').eqTrans ?_
      refine (poly_modMul_congr q' F' R' S' N' G' (a' * D') hprev (.eqRefl f0')).eqTrans ?_
      refine hmod_mul.eqSymm.eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' (a' * D')
        (jet_power_succ q' F' R' S' N' f0' m').eqSymm).eqTrans ?_
      exact poly_mod_eq_self_of_trunc q' F' R' S' N' G' (a' * D') _ hq hF hR hG hpow_tr
  exact himp.impE hm

/-- Fundamental ramification identity: `f0(T)^D ≡ z · U0(T) (mod G, T^N)`. -/
theorem poly_ramified_param_pow_top [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) f0 D ≐ jetAct q F R S N z U0 := by
  intro G
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a (a * D) := prt_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prt_lt_of_two_mul_add_one (a * D) N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G (a * D) :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hDs : Γ ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD
  have hpD_lt : Γ ⊢[PRAAx] lt (pred D) D :=
    lt_congr (.eqRefl (pred D)) hDs.eqSymm (le_refl (succ (pred D)))
  have hprev := poly_ramified_param_pow_lt q F R S N f0 a D z U0 (pred D)
    hq hF hR hf0 ha hD hU0 hN hpD_lt
  have hsp_le : Γ ⊢[PRAAx] le (succ (a * pred D)) (a * D) :=
    prt_succ_mul_le_mul_of_lt a (pred D) D ha hpD_lt
  have hPp_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N f0 (pred D)) (a * D + zero) ≐
      jetPower q F R S N f0 (pred D) :=
    (poly_trunc_congr q F N (.eqRefl _) (add_zero (a * D))).eqTrans
      (poly_trunc_mono q F N _ (succ (a * pred D)) (a * D) pos
        (poly_trunc_power_succ q F R S N f0 a (pred D) hq hF hR hf0.andE₂.andE₁) hsp_le)
  have hf0_tr : Γ ⊢[PRAAx] polyTrunc q F N f0 (a * D + one) ≐ f0 :=
    poly_trunc_mono q F N f0 (succ a) (a * D + one) pos hf0.andE₂.andE₁
      (prt_le_add_one_of_le a (a * D) haD)
  have hdeg_sum : Γ ⊢[PRAAx] le ((a * D + zero) + (a * D + one)) N :=
    prt_le_two_mul_add_two_mul_one (a * D) N hN
  have hmod_mul := poly_mod_mul_eq_modMul q F R S N G (a * D)
    (jetPower q F R S N f0 (pred D)) f0 zero one hq hF hR hG hPp_tr hf0_tr hdeg_sum
  have hpow_mod : Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) f0 D ≐
      polyMod q F R S N G (a * D) (jetPower q F R S N f0 D) := by
    refine (poly_modPow_congr q F R S N G (a * D) (.eqRefl f0) hDs).eqTrans ?_
    refine (poly_modPow_succ q F R S N G (a * D) f0 (pred D)).eqTrans ?_
    refine (poly_modMul_congr q F R S N G (a * D) hprev (.eqRefl f0)).eqTrans ?_
    refine hmod_mul.eqSymm.eqTrans ?_
    exact poly_mod_congr q F R S N G (a * D)
      ((jet_power_succ q F R S N f0 (pred D)).eqSymm.eqTrans (poly_power_congr q F R S N (.eqRefl f0) hDs.eqSymm))
  have hpow_red : Γ ⊢[PRAAx] jetScale q F N one (jetPower q F R S N f0 D) ≐
      jetPower q F R S N f0 D :=
    poly_red_of_trunc q F N _ (succ (a * D)) pos
      (poly_trunc_power_succ q F R S N f0 a D hq hF hR hf0.andE₂.andE₁)
  have hact_red : Γ ⊢[PRAAx] jetScale q F N one (jetAct q F R S N z U0) ≐
      jetAct q F R S N z U0 := poly_act_red q F R S N z U0 pos
  have hsplit : Γ ⊢[PRAAx] jetPower q F R S N f0 D ≐
      jetAdd q F N G (jetAct q F R S N z U0) :=
    (poly_sub_add_cancel q F N (jetPower q F R S N f0 D) (jetAct q F R S N z U0)
      pos hpow_red hact_red).eqSymm
  have hact_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z U0) (a * D) ≐
      jetAct q F R S N z U0 := poly_trunc_act q F R S N z U0 (a * D) pos hU0
  refine hpow_mod.eqTrans ?_
  refine (poly_mod_congr q F R S N G (a * D) hsplit).eqTrans ?_
  refine (poly_mod_add q F R S N G (a * D) G (jetAct q F R S N z U0) hq hF hR hG).eqTrans ?_
  refine (jet_add_congr q F N (poly_mod_self q F R S N G (a * D) hq hF hR hG)
    (poly_mod_eq_self_of_trunc q F R S N G (a * D) _ hq hF hR hG hact_tr)).eqTrans ?_
  exact poly_zero_add q F N _ pos hact_red

/-- Nilpotence of `f0` inside `A`: if `z^k = 0`, then `f0^(D * k) ≡ 0 (mod G, T^N)`. -/
theorem poly_ramified_param_nilpotent [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) f0 (D * k) ≐ jetZero q F N := by
  intro G
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prt_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * (a * D)) N := prt_le_two_mul_of_add_one (a * D) one N hN
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prt_lt_of_two_mul_add_one (a * D) N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G (a * D) :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have htop := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN
  refine (prt_modPow_mul_exp q F R S N G (a * D) f0 D k hq hF hR hG hd h2d).eqTrans ?_
  refine (poly_modPow_congr q F R S N G (a * D) htop (.eqRefl k)).eqTrans ?_
  refine (poly_modPow_act q F R S N G (a * D) z U0 k hq hF hR hG hd).eqTrans ?_
  exact (jet_act_congr q F R S N hz (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _)

/-- Canonical image of the indeterminate `T` modulo `(G, T^N)`. -/
def polyRamifiedIndet (q F R S N G d : PTm n) : PTm n :=
  polyMod q F R S N G d (polyMonomial q F N one (coeffUnit q F R S))
omit [Coefficients] in
ipra_subst polyRamifiedIndet [subst_polyMod, subst_polyMonomial, subst_coeffUnit]

/-- Lifting a derivative inverse witness modulo `(f0, z)` to modulo `f0` in `A`. -/
theorem poly_ramified_inv_witness_of_mod_z [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 V0 u0 b1 b2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hb2 : Γ ⊢[PRAAx] polyTrunc q F N b2 (a * D) ≐ b2)
    (hUV : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 V0 ≐
      jetUnit q F R S N)
    (hinv : let G := polyRamifiedMod q F R S N f0 D z U0
      let d := a * D
      Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N G d (polyDeriv q F N f0) u0) ≐
        jetAdd q F N (polyModMul q F R S N G d f0 b1) (jetAct q F R S N z b2)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let b0 := jetAdd q F N b1
      (polyModMul q F R S N G d (polyModPow q F R S N G d f0 (pred D)) (polyModMul q F R S N G d V0 b2))
    Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyDeriv q F N f0) u0) ≐ polyModMul q F R S N G d f0 b0 := by
  intro G d b0
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prt_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prt_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prt_lt_of_two_mul_add_one d N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hDs : Γ ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD
  have hX_top : Γ ⊢[PRAAx] polyModMul q F R S N G d f0 (polyModPow q F R S N G d f0 (pred D)) ≐
      jetAct q F R S N z U0 :=
    (poly_modMul_comm q F R S N G d f0 _ hq hF).eqTrans
      ((poly_modPow_succ q F R S N G d f0 (pred D)).eqSymm.eqTrans
        ((poly_modPow_congr q F R S N G d (.eqRefl f0) hDs.eqSymm).eqTrans
          (poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN)))
  have hVb_red := poly_modMul_red q F R S N G d V0 b2 hq hF hR hG
  have hterm : Γ ⊢[PRAAx] polyModMul q F R S N G d f0
      (polyModMul q F R S N G d (polyModPow q F R S N G d f0 (pred D)) (polyModMul q F R S N G d V0 b2)) ≐
      jetAct q F R S N z b2 := by
    refine (poly_modMul_assoc q F R S N G d f0 _ (polyModMul q F R S N G d V0 b2) hq hF hR hG h2d).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N G d hX_top (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_act_left q F R S N G d z U0 (polyModMul q F R S N G d V0 b2) hq hF hR hG).eqTrans ?_
    refine jet_act_congr q F R S N (.eqRefl z) ?_
    refine (poly_modMul_assoc q F R S N G d U0 V0 b2 hq hF hR hG h2d).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N G d hUV (.eqRefl b2)).eqTrans ?_
    exact (poly_modMul_unit_left q F R S N G d b2 hq hF hR hG hd).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d b2 hq hF hR hG hb2)
  refine hinv.eqTrans ?_
  exact (jet_add_congr q F N (.eqRefl _) hterm.eqSymm).eqTrans
    (poly_modMul_add_right q F R S N G d f0 b1 _ hq hF hR hG).eqSymm

/-- Constructive Hensel lift of an exact root `(W, U)` of `f0` inside the ramified tower
ring `(R[T]/(T^N)) / (f0(T)^D - z · U0(T))` starting from `w0 = T (mod G)`. -/
theorem poly_ramified_root_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 u0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 (a * D) ≐ u0)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) (polyDeriv q F N f0) u0) ≐
      polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 b0) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let X := polyMod q F R S N G d f0
    let w0 := polyRamifiedIndet q F R S N G d
    let W := polyNewtonRoot q F R S N G d f0 (succ a) w0 u0 (D * k)
    let U := polyNewtonInv q F R S N G d f0 (succ a) w0 u0 (D * k)
    let C := polyNewtonWitC q F R S N G d f0 (succ a) X w0 u0 (jetUnit q F R S N) b0 (D * k)
    Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W ⋏
      polyTrunc q F N U d ≐ U ⋏
      polyTrunc q F N C d ≐ C ⋏
      polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N ⋏
      polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) U ≐
        jetUnit q F R S N ⋏
      W ≐ jetAdd q F N w0 (polyModMul q F R S N G d f0 C) := by
  intro G d X w0 W U C
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prt_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prt_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prt_le_two_mul_one_of_succ d a N hN
  have hmN : Γ ⊢[PRAAx] le (succ a) N := prt_le_succ_of_two_mul_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prt_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hXt : Γ ⊢[PRAAx] polyModPow q F R S N G d X (D * k) ≐ jetZero q F N :=
    (poly_modPow_mod_arg q F R S N G d f0 (D * k) hq hF hR hG).eqTrans
      (poly_ramified_param_nilpotent q F R S N f0 a D z k U0 hq hF hR hf0 ha hD hU0 hN1 hz)
  have hw0_tr : Γ ⊢[PRAAx] polyTrunc q F N w0 d ≐ w0 :=
    poly_mod_trunc q F R S N G d _ hq hF hR hG
  have h2d_a : Γ ⊢[PRAAx] le (two * d + a) N := prt_le_two_mul_add_of_succ d a N hN
  have hf0_w0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 w0 (succ a) ≐
      polyModMul q F R S N G d X (jetUnit q F R S N) := by
    refine (poly_compMod_mod_arg q F R S N G d f0 _ (succ a) hq hF hR hG).eqTrans ?_
    refine (poly_compMod_at_indet q F R S N G d f0 (succ a) hq hF hR hG hd hN).eqTrans ?_
    refine (poly_mod_congr q F R S N G d hf0.andE₂.andE₁).eqTrans ?_
    exact (poly_modMul_unit_right q F R S N G d f0 hq hF hR hG hd).eqSymm.eqTrans
      (poly_modMul_mod_left q F R S N G d f0 (jetUnit q F R S N) hq hF hR hG).eqSymm
  have hdf0_w0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one) ≐
      polyMod q F R S N G d (polyDeriv q F N f0) := by
    refine (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl w0) (prt_monus_succ_one a)).eqTrans ?_
    refine (poly_compMod_mod_arg q F R S N G d (polyDeriv q F N f0) _ a hq hF hR hG).eqTrans ?_
    refine (poly_compMod_at_indet q F R S N G d (polyDeriv q F N f0) a hq hF hR hG hd h2d_a).eqTrans ?_
    exact poly_mod_congr q F R S N G d
      ((poly_trunc_congr q F N (.eqRefl _) (prt_monus_succ_one a).eqSymm).eqTrans
        (poly_deriv_trunc_pred q F N f0 (succ a) pos hf0.andE₂.andE₁))
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one)) u0) ≐
      polyModMul q F R S N G d X b0 :=
    (poly_sub_congr q F N (.eqRefl _)
      ((poly_modMul_congr q F R S N G d hdf0_w0 (.eqRefl u0)).eqTrans
        (poly_modMul_mod_left q F R S N G d (polyDeriv q F N f0) u0 hq hF hR hG))).eqTrans
      (hinv0.eqTrans (poly_modMul_mod_left q F R S N G d f0 b0 hq hF hR hG).eqSymm)
  have hmain := poly_hensel_exact_root q F R S N G d f0 (succ a) X (D * k) w0 u0
    (jetUnit q F R S N) b0 hq hF hR hG hd h2d hmN hXt hw0_tr hu0 hf0_w0 hinv0'
  have hU_eq : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) U ≐ jetUnit q F R S N :=
    (poly_modMul_congr q F R S N G d
      (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl W) (prt_monus_succ_one a).eqSymm)
      (.eqRefl U)).eqTrans hmain.andE₂.andE₂.andE₂.andE₂.andE₁
  have hW_eq : Γ ⊢[PRAAx] W ≐ jetAdd q F N w0 (polyModMul q F R S N G d f0 C) :=
    hmain.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans
      (jet_add_congr q F N (.eqRefl w0) (poly_modMul_mod_left q F R S N G d f0 C hq hF hR hG))
  exact .andI hmain.andE₁ (.andI hmain.andE₂.andE₁ (.andI hmain.andE₂.andE₂.andE₁
    (.andI hmain.andE₂.andE₂.andE₂.andE₁ (.andI hU_eq hW_eq))))

/-- Uniqueness of lifted roots of `f0` in `(R[T]/(T^N)) / (G)` sharing `(w0, u0)` mod `f0`. -/
theorem poly_ramified_root_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hv : Γ ⊢[PRAAx] polyTrunc q F N v (a * D) ≐ v)
    (hw : Γ ⊢[PRAAx] polyTrunc q F N w (a * D) ≐ w)
    (hfv : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 v (succ a) ≐
      jetZero q F N)
    (hfw : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 w (succ a) ≐
      jetZero q F N)
    (hv0 : Γ ⊢[PRAAx] v ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 c2))
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) (polyDeriv q F N f0) u0) ≐
      polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 b0) :
    Γ ⊢[PRAAx] w ≐ v := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  let X := polyMod q F R S N G d f0
  let w0 := polyRamifiedIndet q F R S N G d
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prt_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prt_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prt_le_two_mul_one_of_succ d a N hN
  have h2da : Γ ⊢[PRAAx] le (two * d + a) N := prt_le_two_mul_add_of_succ d a N hN
  have hmN : Γ ⊢[PRAAx] le (succ a) N := prt_le_succ_of_two_mul_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prt_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hXt : Γ ⊢[PRAAx] polyModPow q F R S N G d X (D * k) ≐ jetZero q F N :=
    (poly_modPow_mod_arg q F R S N G d f0 (D * k) hq hF hR hG).eqTrans
      (poly_ramified_param_nilpotent q F R S N f0 a D z k U0 hq hF hR hf0 ha hD hU0 hN1 hz)
  have hw0_red : Γ ⊢[PRAAx] jetScale q F N one w0 ≐ w0 :=
    poly_mod_red q F R S N G d _ hq hF hR hG
  have hdf0_w0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one) ≐
      polyMod q F R S N G d (polyDeriv q F N f0) := by
    refine (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl w0) (prt_monus_succ_one a)).eqTrans ?_
    refine (poly_compMod_mod_arg q F R S N G d (polyDeriv q F N f0) _ a hq hF hR hG).eqTrans ?_
    refine (poly_compMod_at_indet q F R S N G d (polyDeriv q F N f0) a hq hF hR hG hd h2da).eqTrans ?_
    exact poly_mod_congr q F R S N G d
      ((poly_trunc_congr q F N (.eqRefl _) (prt_monus_succ_one a).eqSymm).eqTrans
        (poly_deriv_trunc_pred q F N f0 (succ a) pos hf0.andE₂.andE₁))
  have hv0' : Γ ⊢[PRAAx] v ≐ jetAdd q F N w0 (polyModMul q F R S N G d X c1) :=
    hv0.eqTrans (jet_add_congr q F N (.eqRefl w0) (poly_modMul_mod_left q F R S N G d f0 c1 hq hF hR hG).eqSymm)
  have hw0' : Γ ⊢[PRAAx] w ≐ jetAdd q F N w0 (polyModMul q F R S N G d X c2) :=
    hw0.eqTrans (jet_add_congr q F N (.eqRefl w0) (poly_modMul_mod_left q F R S N G d f0 c2 hq hF hR hG).eqSymm)
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one)) u0) ≐
      polyModMul q F R S N G d X b0 :=
    (poly_sub_congr q F N (.eqRefl _)
      ((poly_modMul_congr q F R S N G d hdf0_w0 (.eqRefl u0)).eqTrans
        (poly_modMul_mod_left q F R S N G d (polyDeriv q F N f0) u0 hq hF hR hG))).eqTrans
      (hinv0.eqTrans (poly_modMul_mod_left q F R S N G d f0 b0 hq hF hR hG).eqSymm)
  exact poly_hensel_root_unique q F R S N G d f0 (succ a) X (D * k) w0 u0 b0 c1 c2 v w
    hq hF hR hG hd h2d hmN hXt hw0_red hv hw hfv hfw hv0' hw0' hinv0'

/-- Ring embedding `ι_E : R[T]/(f0) → (R[T]/(T^N))/(G)` via evaluation at `W`. -/
def polyTowerEmbed (q F R S N G d W a P : PTm n) : PTm n :=
  polyCompMod q F R S N G d P W a
omit [Coefficients] in
ipra_subst polyTowerEmbed [subst_polyCompMod]

theorem poly_towerEmbed_congr (q F R S N G d a : PTm n) {W W' P P' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a P ≐
      polyTowerEmbed q F R S N G d W' a P' :=
  poly_compMod_congr q F R S N G d hP hW (.eqRefl a)

theorem poly_towerEmbed_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTowerEmbed q F R S N G d W a P) d ≐
      polyTowerEmbed q F R S N G d W a P :=
  poly_compMod_trunc q F R S N G d P W a hq hF hR hG

theorem poly_towerEmbed_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyTowerEmbed q F R S N G d W a P) ≐
      polyTowerEmbed q F R S N G d W a P :=
  poly_compMod_red q F R S N G d P W a hq hF hR hG

theorem poly_towerEmbed_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (jetZero q F N) ≐ jetZero q F N :=
  poly_compMod_zero_poly q F R S N G d W a hq hF hR hG haN

theorem poly_towerEmbed_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] le one a) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  poly_compMod_unit q F R S N G d W a hq hF hR hG hd ha haN

theorem poly_towerEmbed_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (jetAdd q F N A B) ≐
      jetAdd q F N (polyTowerEmbed q F R S N G d W a A) (polyTowerEmbed q F R S N G d W a B) :=
  poly_compMod_add q F R S N G d A B W a hq hF hR hG haN

theorem poly_towerEmbed_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a c P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (jetAct q F R S N c P) ≐
      jetAct q F R S N c (polyTowerEmbed q F R S N G d W a P) :=
  poly_compMod_act q F R S N G d c P W a hq hF hR hG haN

theorem poly_towerEmbed_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a c P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (jetScale q F N c P) ≐
      jetScale q F N c (polyTowerEmbed q F R S N G d W a P) :=
  poly_compMod_scale q F R S N G d c P W a hq hF hR hG haN

theorem poly_towerEmbed_neg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (polyNeg q F N P) ≐
      polyNeg q F N (polyTowerEmbed q F R S N G d W a P) :=
  poly_compMod_neg q F R S N G d P W a hq hF hR hG haN

theorem poly_towerEmbed_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (polySub q F N A B) ≐
      polySub q F N (polyTowerEmbed q F R S N G d W a A) (polyTowerEmbed q F R S N G d W a B) :=
  poly_compMod_sub q F R S N G d A B W a hq hF hR hG haN

/-- Because `f0(W) ≡ 0 (mod G)`, `ι_E(P mod f0)` coincides with evaluating `P` directly at `W`. -/
theorem poly_towerEmbed_mod_f0 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 W a P m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (ham : Γ ⊢[PRAAx] le a m) (hsmN : Γ ⊢[PRAAx] le (succ m) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P m ≐ P) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (polyMod q F R S N f0 a P) ≐
      polyCompMod q F R S N G d P W m := by
  have pos := le_trans Common.one_le_two hq
  have hmN : Γ ⊢[PRAAx] le m N := le_trans (le_succ_self m) hsmN
  have hma_eq : Γ ⊢[PRAAx] a + monus m a ≐ m := prt_add_monus a m ham
  have hmaN : Γ ⊢[PRAAx] le (a + monus m a) N := le_congr hma_eq.eqSymm (.eqRefl N) hmN
  have hP_tr : Γ ⊢[PRAAx] polyTrunc q F N P (a + monus m a) ≐ P :=
    (poly_trunc_congr q F N (.eqRefl P) hma_eq).eqTrans hP
  have hP_red : Γ ⊢[PRAAx] jetScale q F N one P ≐ P :=
    poly_red_of_trunc q F N P m pos hP
  have hQ_tr : Γ ⊢[PRAAx] polyTrunc q F N (polyModQuot q F R S N f0 a P) (monus m a) ≐
      polyModQuot q F R S N f0 a P :=
    poly_modQuot_trunc_of_trunc q F R S N f0 a P (monus m a) hq hF hR hf0 hP_tr hmaN
  have hsum_eq : Γ ⊢[PRAAx] monus m a + succ a ≐ succ m :=
    (add_succ (monus m a) a).eqTrans
      (congrSucc ((add_comm (monus m a) a).eqTrans hma_eq))
  have hsumN : Γ ⊢[PRAAx] le (monus m a + succ a) N :=
    le_congr hsum_eq.eqSymm (.eqRefl N) hsmN
  let Q0 := polyModQuot q F R S N f0 a P
  let R0 := polyMod q F R S N f0 a P
  have hQf0_m : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N Q0 f0) m ≐
      jetMul q F R S N Q0 f0 :=
    (poly_trunc_congr q F N (.eqRefl _) ((add_comm (monus m a) a).eqTrans hma_eq).eqSymm).eqTrans
      (poly_trunc_mul_succ_right q F R S N Q0 f0 (monus m a) a pos hQ_tr hf0.andE₂.andE₁)
  have hQf0_0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d (jetMul q F R S N Q0 f0) W m ≐
      jetZero q F N := by
    refine (poly_compMod_stabilize q F R S N G d _ m W (succ m) hq hF hR hG hQf0_m
      (le_succ_self m) hsmN).eqSymm.eqTrans ?_
    refine (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl W) hsum_eq.eqSymm).eqTrans ?_
    refine (poly_compMod_mul q F R S N G d Q0 f0 W (monus m a) (succ a)
      hq hF hR hG hd h2d hQ_tr hf0.andE₂.andE₁ hsumN).eqTrans ?_
    exact (poly_modMul_congr q F R S N G d (.eqRefl _) hf0W).eqTrans
      (poly_modMul_zero_right q F R S N G d _ hq hF hR hG)
  have hR0_m : Γ ⊢[PRAAx] polyCompMod q F R S N G d R0 W m ≐ polyTowerEmbed q F R S N G d W a R0 :=
    poly_compMod_stabilize q F R S N G d R0 a W m hq hF hR hG
      (poly_mod_trunc q F R S N f0 a P hq hF hR hf0) ham hmN
  have sp := poly_mod_spec q F R S N f0 a P hq hF hR hf0 hP_red
  refine hR0_m.eqSymm.eqTrans ?_
  refine ((poly_zero_add q F N _ pos (poly_compMod_red q F R S N G d R0 W m hq hF hR hG)).eqSymm.eqTrans ?_)
  refine ((jet_add_congr q F N hQf0_0.eqSymm (.eqRefl _)).eqTrans ?_)
  exact (poly_compMod_add q F R S N G d (jetMul q F R S N Q0 f0) R0 W m hq hF hR hG hmN).eqSymm.eqTrans
    (poly_compMod_congr q F R S N G d sp.andE₂.andE₂.eqSymm (.eqRefl W) (.eqRefl m))

/-- Multiplicativity of the ring embedding `ι_E : E = R[T]/(f0) → (R[T]/(T^N))/(G)`. -/
theorem poly_towerEmbed_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 W a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B a ≐ B) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (polyModMul q F R S N f0 a A B) ≐
      polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a A) (polyTowerEmbed q F R S N G d W a B) := by
  have pos := le_trans Common.one_le_two hq
  have h2a_sum : Γ ⊢[PRAAx] two * a ≐ a + a := by ipra_ring
  have ha2a : Γ ⊢[PRAAx] le a (two * a) :=
    le_congr (.eqRefl a) h2a_sum.eqSymm (le_add_right a a)
  have h2a_N_le : Γ ⊢[PRAAx] le (two * a) N := le_trans (le_succ_self (two * a)) h2a_N
  have hAB_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) (two * a) ≐
      jetMul q F R S N A B :=
    (poly_trunc_congr q F N (.eqRefl _) h2a_sum).eqTrans
      (poly_trunc_mul q F R S N A B a a pos hA hB)
  have hA_mod : Γ ⊢[PRAAx] polyMod q F R S N f0 a A ≐ A :=
    poly_mod_eq_self_of_trunc q F R S N f0 a A hq hF hR hf0 hA
  have hB_mod : Γ ⊢[PRAAx] polyMod q F R S N f0 a B ≐ B :=
    poly_mod_eq_self_of_trunc q F R S N f0 a B hq hF hR hf0 hB
  unfold polyModMul
  refine (poly_towerEmbed_congr q F R S N G d a (.eqRefl W)
    (poly_mod_congr q F R S N f0 a (jet_mul_congr q F R S N hA_mod hB_mod))).eqTrans ?_
  refine (poly_towerEmbed_mod_f0 q F R S N G d f0 W a (jetMul q F R S N A B) (two * a)
    hq hF hR hG hd h2d hf0 hf0W ha2a h2a_N hAB_tr).eqTrans ?_
  exact (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl W) h2a_sum).eqTrans
    (poly_compMod_mul q F R S N G d A B W a a hq hF hR hG hd h2d hA hB
      (le_congr h2a_sum (.eqRefl N) h2a_N_le))

/-! ## Section 2: Basis Vectors, Encoder `Φ`, Recentering Sweep & Nakayama Decoder `Ψ` -/

/-- Zero length-`D` coordinate vector in `E^D`. -/
def polyTowerVecZero (q F N D : PTm n) : PTm n :=
  sequence (var 1) D (jetZero q F N)
omit [Coefficients] in
ipra_subst polyTowerVecZero [subst_sequence, subst_jetZero]

theorem poly_towerVecZero_at (q F N D j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecZero q F N D) j ≐ jetZero q F N := by
  refine (sequence_decode (var 1) hj).eqTrans ?_
  ipra_eval [subst_jetZero]

/-- Coordinatewise sum of two length-`D` coordinate vectors in `E^D`. -/
def polyTowerVecAdd (q F N D v1 v2 : PTm n) : PTm n :=
  sequence (jetAdd (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (fstT (sndT (sndT (sndT (var 1))))) (var 0))
    (entry (sndT (sndT (sndT (sndT (var 1))))) (var 0)))
    D (pairT q (pairT F (pairT N (pairT v1 v2))))
omit [Coefficients] in
ipra_subst polyTowerVecAdd [subst_sequence, subst_jetAdd, subst_entry]

theorem poly_towerVecAdd_at (q F N D v1 v2 j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecAdd q F N D v1 v2) j ≐
      jetAdd q F N (entry v1 j) (entry v2 j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_jetAdd, subst_entry]

/-- Coordinatewise difference of two length-`D` coordinate vectors in `E^D`. -/
def polyTowerVecSub (q F N D v1 v2 : PTm n) : PTm n :=
  sequence (polySub (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (fstT (sndT (sndT (sndT (var 1))))) (var 0))
    (entry (sndT (sndT (sndT (sndT (var 1))))) (var 0)))
    D (pairT q (pairT F (pairT N (pairT v1 v2))))
omit [Coefficients] in
ipra_subst polyTowerVecSub [subst_sequence, subst_polySub, subst_entry]

theorem poly_towerVecSub_at (q F N D v1 v2 j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecSub q F N D v1 v2) j ≐
      polySub q F N (entry v1 j) (entry v2 j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_polySub, subst_entry]

/-- Scalar-coefficient action `c • v` across a length-`D` coordinate vector in `E^D`. -/
def polyTowerVecAct (q F R S N c D v : PTm n) : PTm n :=
  sequence (jetAct (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
      (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
      (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
      (entry (sndT (sndT (sndT (var 1)))) (var 0)))
    D (pairT (pairT (pairT q F) (pairT R S)) (pairT N (pairT c v)))
omit [Coefficients] in
ipra_subst polyTowerVecAct [subst_sequence, subst_jetAct, subst_entry]

theorem poly_towerVecAct_at (q F R S N c D v j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecAct q F R S N c D v) j ≐
      jetAct q F R S N c (entry v j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_jetAct, subst_entry]

/-- Basis coordinate vector placing `A` at index `k < D` and zero elsewhere. -/
def polyTowerVecSingle (q F N D k A : PTm n) : PTm n :=
  sequence (jetScale (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
      (eqb (var 0) (fstT (sndT (sndT (sndT (var 1))))))
      (sndT (sndT (sndT (sndT (var 1))))))
    D (pairT q (pairT F (pairT N (pairT k A))))
omit [Coefficients] in
ipra_subst polyTowerVecSingle [subst_sequence, subst_jetScale, subst_eqb]

theorem poly_towerVecSingle_at (q F N D k A j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecSingle q F N D k A) j ≐
      jetScale q F N (eqb j k) A := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_jetScale, subst_eqb]

/-- Functorial `jetMap` transport across a length-`D` coordinate vector. -/
def polyTowerVecMap (φ : PTm 2) (N x D v : PTm n) : PTm n :=
  sequence (jetMap φ (fstT (var 1)) (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0)))
    D (pairT N (pairT x v))
omit [Coefficients] in
ipra_subst polyTowerVecMap [subst_sequence, subst_jetMap, subst_entry]

omit [Coefficients] in
theorem poly_towerVecMap_at (φ : PTm 2) (N x D v j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecMap φ N x D v) j ≐ jetMap φ N x (entry v j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_jetMap, subst_entry]

/-- Formula expressing that every coordinate `j < D` of `v` has degree `< a`. -/
def polyTowerVecTruncFm (q F N a D v : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
      (entry (Syn.shift v) (var 0)) (Syn.shift a) ≐
      entry (Syn.shift v) (var 0))
omit [Coefficients] in
ipra_subst polyTowerVecTruncFm [subst_polyTrunc, subst_entry, Syn.subst_shift, Syn.shift_subst]

/-- Formula expressing entrywise equality of two length-`D` coordinate vectors. -/
def polyTowerVecEqFm (D v1 v2 : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    entry (Syn.shift v1) (var 0) ≐ entry (Syn.shift v2) (var 0))
omit [Coefficients] in
ipra_subst polyTowerVecEqFm [subst_entry, Syn.subst_shift, Syn.shift_subst]

/-- Formula expressing that all coordinates `j < D` of `v` are `jetZero`. -/
def polyTowerVecZeroFm (q F N D v : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    entry (Syn.shift v) (var 0) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))
omit [Coefficients] in
ipra_subst polyTowerVecZeroFm [subst_entry, subst_jetZero, Syn.subst_shift, Syn.shift_subst]

theorem poly_towerVecTrunc_at (q F N a D v j : PTm n)
    (hv : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] polyTrunc q F N (entry v j) a ≐ entry v j := by
  have hspec := Prf.allE j hv
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_polyTrunc,
    subst_entry, Syn.subst_inst_shift] at hspec
  exact hspec.impE hj

theorem poly_towerVecZero_of_fm (q F N D v j : PTm n)
    (hv : Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D v) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry v j ≐ jetZero q F N := by
  have hspec := Prf.allE j hv
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_jetZero,
    Syn.subst_inst_shift] at hspec
  exact hspec.impE hj

omit [Coefficients] in
theorem poly_towerVecEq_at (D v1 v2 j : PTm n)
    (hv : Γ ⊢[PRAAx] polyTowerVecEqFm D v1 v2) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry v1 j ≐ entry v2 j := by
  have hspec := Prf.allE j hv
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
    Syn.subst_inst_shift] at hspec
  exact hspec.impE hj

theorem poly_towerVecAdd_trunc [ModularCoefficients]
    (q F N a D v1 v2 : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hv1 : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v1)
    (hv2 : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v2) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecAdd q F N D v1 v2) := by
  ipra_enter [hj] with [pos, hv1, hv2] using
    [subst_polyTowerVecTruncFm, subst_polyTowerVecAdd, subst_polyTrunc, subst_entry]
  ipra_scope j sh Δ shifting [q, F, N, a, D, v1, v2]
  exact (poly_trunc_congr q' F' N' (poly_towerVecAdd_at q' F' N' D' v1' v2' j hj) (.eqRefl a')).eqTrans
    ((poly_trunc_add q' F' N' (entry v1' j) (entry v2' j) a' pos
      (poly_towerVecTrunc_at q' F' N' a' D' v1' j hv1 hj)
      (poly_towerVecTrunc_at q' F' N' a' D' v2' j hv2 hj)).eqTrans
      (poly_towerVecAdd_at q' F' N' D' v1' v2' j hj).eqSymm)

theorem poly_towerVecSub_trunc [ModularCoefficients]
    (q F N a D v1 v2 : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hv1 : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v1)
    (hv2 : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v2) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecSub q F N D v1 v2) := by
  ipra_enter [hj] with [pos, hv1, hv2] using
    [subst_polyTowerVecTruncFm, subst_polyTowerVecSub, subst_polyTrunc, subst_entry]
  ipra_scope j sh Δ shifting [q, F, N, a, D, v1, v2]
  exact (poly_trunc_congr q' F' N' (poly_towerVecSub_at q' F' N' D' v1' v2' j hj) (.eqRefl a')).eqTrans
    ((poly_trunc_sub q' F' N' (entry v1' j) (entry v2' j) a' pos
      (poly_towerVecTrunc_at q' F' N' a' D' v1' j hv1 hj)
      (poly_towerVecTrunc_at q' F' N' a' D' v2' j hv2 hj)).eqTrans
      (poly_towerVecSub_at q' F' N' D' v1' v2' j hj).eqSymm)

theorem poly_towerVecAct_trunc [ModularCoefficients]
    (q F R S N c a D v : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecAct q F R S N c D v) := by
  ipra_enter [hj] with [pos, hv] using
    [subst_polyTowerVecTruncFm, subst_polyTowerVecAct, subst_polyTrunc, subst_entry]
  ipra_scope j sh Δ shifting [q, F, R, S, N, c, a, D, v]
  exact (poly_trunc_congr q' F' N' (poly_towerVecAct_at q' F' R' S' N' c' D' v' j hj) (.eqRefl a')).eqTrans
    ((poly_trunc_act q' F' R' S' N' c' (entry v' j) a' pos
      (poly_towerVecTrunc_at q' F' N' a' D' v' j hv hj)).eqTrans
      (poly_towerVecAct_at q' F' R' S' N' c' D' v' j hj).eqSymm)

private def polyTowerEncodeData (q F R S N G d f0 a W c : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT (pairT N G) (pairT d f0)) (pairT a (pairT W c)))
omit [Coefficients] in
ipra_subst polyTowerEncodeData

private def polyTowerEncodeStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let ngd := sndT (var 0)
  let N := fstT (fstT (fstT ngd))
  jetZero (fstT qF) (sndT qF) N

private def polyTowerEncodeStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let body := sndT (var 2)
  let ng := fstT (fstT body)
  let df0 := sndT (fstT body)
  let aWc := sndT body
  let a := fstT aWc
  let Wc := sndT aWc
  let W := fstT Wc
  let c := sndT Wc
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let f0 := sndT df0
  jetAdd q F N (var 1)
    (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry c (var 0)))
      (polyModPow q F R S N G d f0 (var 0)))

/-- Constructive `E[X]`-basis encoder `Φ(c) = ∑_{j < m} ι_E(c_j) · X^j (mod G, T^N)`. -/
def polyTowerEncode (q F R S N G d f0 a W c m : PTm n) : PTm n :=
  ap2 (rec2 polyTowerEncodeStart polyTowerEncodeStep) m
    (polyTowerEncodeData q F R S N G d f0 a W c)
omit [Coefficients] in
ipra_subst polyTowerEncode [subst_ap2, subst_polyTowerEncodeData]

theorem poly_towerEncode_congr (q F R S N G d f0 a : PTm n) {W W' c c' m m' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hc : Γ ⊢[PRAAx] c ≐ c') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c m ≐
      polyTowerEncode q F R S N G d f0 a W' c' m' := by
  unfold polyTowerEncode polyTowerEncodeData
  exact congrAp2 _ hm (Common.congrPairT (.eqRefl _)
    (Common.congrPairT (.eqRefl _) (Common.congrPairT (.eqRefl a) (Common.congrPairT hW hc))))

theorem poly_towerEncode_zero (q F R S N G d f0 a W c : PTm n) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c zero ≐ jetZero q F N := by
  refine (rec2_zero polyTowerEncodeStart polyTowerEncodeStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerEncodeStart (polyTowerEncodeData q F R S N G d f0 a W c) ≐ _
  ipra_eval [inst1, polyTowerEncodeStart, polyTowerEncodeData, subst_jetZero]

theorem poly_towerEncode_succ (q F R S N G d f0 a W c m : PTm n) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c (succ m) ≐
      jetAdd q F N (polyTowerEncode q F R S N G d f0 a W c m)
        (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry c m))
          (polyModPow q F R S N G d f0 m)) := by
  refine (rec2_succ polyTowerEncodeStart polyTowerEncodeStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerEncodeStep m
    (polyTowerEncode q F R S N G d f0 a W c m)
    (polyTowerEncodeData q F R S N G d f0 a W c) ≐ _
  ipra_eval [polyTowerEncodeStep, polyTowerEncodeData, subst_jetAdd, subst_polyModMul,
    subst_polyTowerEmbed, subst_polyModPow, subst_entry]

theorem poly_towerEncode_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTowerEncode q F R S N G d f0 a W c m) d ≐
      polyTowerEncode q F R S N G d f0 a W c m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyTrunc, subst_polyTowerEncode]
  · exact (poly_trunc_congr q F N (poly_towerEncode_zero q F R S N G d f0 a W c) (.eqRefl d)).eqTrans
      ((poly_trunc_zero q F N d pos).eqTrans (poly_towerEncode_zero q F R S N G d f0 a W c).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyTowerEncode]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c]
    refine (poly_trunc_congr q' F' N'
      (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m') (.eqRefl d')).eqTrans ?_
    exact (poly_trunc_add q' F' N' _ _ d' pos ih
      (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
      (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m').eqSymm

theorem poly_towerEncode_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyTowerEncode q F R S N G d f0 a W c m) ≐
      polyTowerEncode q F R S N G d f0 a W c m :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_towerEncode_trunc q F R S N G d f0 a W c m hq hF hR hG)

/-- Entrywise congruence of `polyTowerEncode`. -/
theorem poly_towerEncode_congr_entries
    (q F R S N G d f0 a W c1 c2 D m : PTm n)
    (hmD : Γ ⊢[PRAAx] le m D)
    (heq : Γ ⊢[PRAAx] polyTowerVecEqFm D c1 c2) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c1 m ≐
      polyTowerEncode q F R S N G d f0 a W c2 m := by
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W c1 m ≐
      polyTowerEncode q F R S N G d f0 a W c2 m := by
    ipra_induct m using [subst_polyTowerEncode]
    · ipra_enter [_h0] using [subst_polyTowerEncode]
      exact (poly_towerEncode_zero q F R S N G d f0 a W c1).eqTrans
        (poly_towerEncode_zero q F R S N G d f0 a W c2).eqSymm
    · ipra_step [ih] with [heq] using [subst_polyTowerEncode]
      ipra_enter [hm'] with [ih, heq] using [subst_polyTowerEncode]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c1, c2, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hent := poly_towerVecEq_at D' c1' c2' m' heq hm'
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c1' m').eqTrans
        ((jet_add_congr q' F' N' hprev
          (poly_modMul_congr q' F' R' S' N' G' d'
            (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hent) (.eqRefl _))).eqTrans
          (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c2' m').eqSymm)
  exact himp.impE hmD

theorem poly_towerEncode_zero_of_entries [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N) (hmD : Γ ⊢[PRAAx] le m D)
    (hzero : Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D c) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W c m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyTowerEncode, subst_jetZero]
    · ipra_enter [_h0] using [subst_polyTowerEncode, subst_jetZero]
      exact poly_towerEncode_zero q F R S N G d f0 a W c
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN, hzero] using [subst_polyTowerEncode, subst_jetZero]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, haN, hzero] using [subst_polyTowerEncode, subst_jetZero]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hz' := poly_towerVecZero_of_fm q' F' N' D' c' m' hzero hm'
      have hterm0 : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' m'))
          (polyModPow q' F' R' S' N' G' d' f0' m') ≐ jetZero q' F' N' :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hz').eqTrans
            (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q' F' R' S' N' G' d' _ hq hF hR hG)
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m').eqTrans
        ((jet_add_congr q' F' N' hprev hterm0).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))
  exact himp.impE hmD

theorem poly_towerEncode_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W v1 v2 D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecAdd q F N D v1 v2) m ≐
      jetAdd q F N (polyTowerEncode q F R S N G d f0 a W v1 m)
        (polyTowerEncode q F R S N G d f0 a W v2 m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecAdd q F N D v1 v2) m ≐
      jetAdd q F N (polyTowerEncode q F R S N G d f0 a W v1 m)
        (polyTowerEncode q F R S N G d f0 a W v2 m) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecAdd, subst_jetAdd]
    · ipra_enter [_h0] with [pos] using [subst_polyTowerEncode, subst_polyTowerVecAdd, subst_jetAdd]
      exact (poly_towerEncode_zero q F R S N G d f0 a W _).eqTrans
        ((poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
          (jet_add_congr q F N
            (poly_towerEncode_zero q F R S N G d f0 a W v1).eqSymm
            (poly_towerEncode_zero q F R S N G d f0 a W v2).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecAdd, subst_jetAdd]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecAdd, subst_jetAdd]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, v1, v2, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hterm : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry (polyTowerVecAdd q' F' N' D' v1' v2') m'))
          (polyModPow q' F' R' S' N' G' d' f0' m') ≐
          jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry v1' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m'))
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry v2' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m')) :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
            (poly_towerVecAdd_at q' F' N' D' v1' v2' m' hm')).eqTrans
            (poly_towerEmbed_add q' F' R' S' N' G' d' W' a' (entry v1' m') (entry v2' m')
              hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_add_left q' F' R' S' N' G' d' _ _ _ hq hF hR hG)
      refine (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans ?_
      refine (jet_add_congr q' F' N' hprev hterm).eqTrans ?_
      refine (prt_jet_add_interchange q' F' N' _ _ _ _ pos).eqTrans ?_
      exact jet_add_congr q' F' N'
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' v1' m').eqSymm
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' v2' m').eqSymm
  exact himp.impE hmD

theorem poly_towerEncode_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W v1 v2 D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecSub q F N D v1 v2) m ≐
      polySub q F N (polyTowerEncode q F R S N G d f0 a W v1 m)
        (polyTowerEncode q F R S N G d f0 a W v2 m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecSub q F N D v1 v2) m ≐
      polySub q F N (polyTowerEncode q F R S N G d f0 a W v1 m)
        (polyTowerEncode q F R S N G d f0 a W v2 m) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecSub, subst_polySub]
    · ipra_enter [_h0] with [pos] using [subst_polyTowerEncode, subst_polyTowerVecSub, subst_polySub]
      exact (poly_towerEncode_zero q F R S N G d f0 a W _).eqTrans
        ((poly_sub_zero q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
          (poly_sub_congr q F N
            (poly_towerEncode_zero q F R S N G d f0 a W v1).eqSymm
            (poly_towerEncode_zero q F R S N G d f0 a W v2).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecSub, subst_polySub]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecSub, subst_polySub]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, v1, v2, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hterm : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry (polyTowerVecSub q' F' N' D' v1' v2') m'))
          (polyModPow q' F' R' S' N' G' d' f0' m') ≐
          polySub q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry v1' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m'))
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry v2' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m')) :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
            (poly_towerVecSub_at q' F' N' D' v1' v2' m' hm')).eqTrans
            (poly_towerEmbed_sub q' F' R' S' N' G' d' W' a' (entry v1' m') (entry v2' m')
              hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_sub_left q' F' R' S' N' G' d' _ _ _ hq hF hR hG
            (poly_towerEmbed_red q' F' R' S' N' G' d' W' a' (entry v2' m') hq hF hR hG))
      refine (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans ?_
      refine (jet_add_congr q' F' N' hprev hterm).eqTrans ?_
      refine (prt_jet_sub_interchange q' F' N' _ _ _ _ pos).eqTrans ?_
      exact poly_sub_congr q' F' N'
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' v1' m').eqSymm
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' v2' m').eqSymm
  exact himp.impE hmD

theorem poly_towerEncode_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c v D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecAct q F R S N c D v) m ≐
      jetAct q F R S N c (polyTowerEncode q F R S N G d f0 a W v m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecAct q F R S N c D v) m ≐
      jetAct q F R S N c (polyTowerEncode q F R S N G d f0 a W v m) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecAct, subst_jetAct]
    · ipra_enter [_h0] with [pos] using [subst_polyTowerEncode, subst_polyTowerVecAct, subst_jetAct]
      exact (poly_towerEncode_zero q F R S N G d f0 a W _).eqTrans
        ((poly_act_zero_poly q F R S N c pos).eqSymm.eqTrans
          (jet_act_congr q F R S N (.eqRefl c)
            (poly_towerEncode_zero q F R S N G d f0 a W v).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecAct, subst_jetAct]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecAct, subst_jetAct]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c, v, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hterm : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry (polyTowerVecAct q' F' R' S' N' c' D' v') m'))
          (polyModPow q' F' R' S' N' G' d' f0' m') ≐
          jetAct q' F' R' S' N' c'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry v' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m')) :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
            (poly_towerVecAct_at q' F' R' S' N' c' D' v' m' hm')).eqTrans
            (poly_towerEmbed_act q' F' R' S' N' G' d' W' a' c' (entry v' m') hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_act_left q' F' R' S' N' G' d' c' _ _ hq hF hR hG)
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans
        ((jet_add_congr q' F' N' hprev hterm).eqTrans
          ((poly_act_add_poly q' F' R' S' N' c' _ _ pos).eqSymm.eqTrans
            (jet_act_congr q' F' R' S' N' (.eqRefl c')
              (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' v' m').eqSymm)))
  exact himp.impE hmD

private theorem prt_encode_single_low [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W D k A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N)
    (hmk : Γ ⊢[PRAAx] le m k) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecSingle q F N D k A) m ≐
      jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] (le m k ⋏ le m D) ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecSingle q F N D k A) m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_jetZero]
    · ipra_enter [_h0] using [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_jetZero]
      exact poly_towerEncode_zero q F R S N G d f0 a W _
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_jetZero]
      ipra_enter [hm] with [ih, pos, hq, hF, hR, hG, haN] using
        [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_jetZero]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, D, k, A]
      have hprev := ih.impE (.andI (le_trans (le_succ_self m') hm.andE₁) (le_trans (le_succ_self m') hm.andE₂))
      have hne0 : Δ ⊢[PRAAx] eqb m' k' ≐ zero := eqb_of_ne (Common.ne_of_lt hm.andE₁)
      have hent0 : Δ ⊢[PRAAx] entry (polyTowerVecSingle q' F' N' D' k' A') m' ≐ jetZero q' F' N' :=
        (poly_towerVecSingle_at q' F' N' D' k' A' m' hm.andE₂).eqTrans
          ((jet_scale_congr q' F' N' hne0 (.eqRefl A')).eqTrans
            (prt_jet_scale_zero_scalar q' F' N' A' pos))
      have hterm0 : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry (polyTowerVecSingle q' F' N' D' k' A') m'))
          (polyModPow q' F' R' S' N' G' d' f0' m') ≐ jetZero q' F' N' :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hent0).eqTrans
            (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q' F' R' S' N' G' d' _ hq hF hR hG)
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans
        ((jet_add_congr q' F' N' hprev hterm0).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))
  exact himp.impE (.andI hmk hmD)

/-- Encoding a single-entry basis vector `e_k · A` (`k < m ≤ D`) gives `ι_E(A) · X^k`. -/
theorem poly_towerEncode_single [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W D k A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (haN : Γ ⊢[PRAAx] le a N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hkm : Γ ⊢[PRAAx] lt k m) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecSingle q F N D k A) m ≐
      polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a A) (polyModPow q F R S N G d f0 k) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] (lt k m ⋏ le m D) ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecSingle q F N D k A) m ≐
      polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a A) (polyModPow q F R S N G d f0 k) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_polyModMul,
      subst_polyTowerEmbed, subst_polyModPow]
    · ipra_enter [h] using [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_polyModMul,
        subst_polyTowerEmbed, subst_polyModPow]
      exact le_lt_absurd _ (zero_le k) h.andE₁
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN, hA] using
        [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_polyModMul,
          subst_polyTowerEmbed, subst_polyModPow]
      ipra_enter [hm] with [ih, pos, hq, hF, hR, hG, haN, hA] using
        [subst_polyTowerEncode, subst_polyTowerVecSingle, subst_polyModMul,
          subst_polyTowerEmbed, subst_polyModPow]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, D, k, A]
      have hmD' : Δ ⊢[PRAAx] le m' D' := le_trans (le_succ_self m') hm.andE₂
      refine (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans ?_
      refine .orE (Order.lt_succ_cases hm.andE₁) ?_ ?_
      · have hprev := ih.wk.impE (.andI Prf.hyp0 hmD'.wk)
        have hne0 : (lt k' m' :: Δ) ⊢[PRAAx] eqb m' k' ≐ zero :=
          eqb_of_ne (.impI ((Common.ne_of_lt Prf.hyp0).wk.impE Prf.hyp0.eqSymm))
        have hent0 : (lt k' m' :: Δ) ⊢[PRAAx]
            entry (polyTowerVecSingle q' F' N' D' k' A') m' ≐ jetZero q' F' N' :=
          (poly_towerVecSingle_at q' F' N' D' k' A' m' hm.andE₂.wk).eqTrans
            ((jet_scale_congr q' F' N' hne0 (.eqRefl A')).eqTrans
              (prt_jet_scale_zero_scalar q' F' N' A' pos.wk))
        have hterm0 : (lt k' m' :: Δ) ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a'
              (entry (polyTowerVecSingle q' F' N' D' k' A') m'))
            (polyModPow q' F' R' S' N' G' d' f0' m') ≐ jetZero q' F' N' :=
          (poly_modMul_congr q' F' R' S' N' G' d'
            ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hent0).eqTrans
              (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq.wk hF.wk hR.wk hG.wk haN.wk))
            (.eqRefl _)).eqTrans
            (poly_modMul_zero_left q' F' R' S' N' G' d' _ hq.wk hF.wk hR.wk hG.wk)
        exact (jet_add_congr q' F' N' hprev hterm0).eqTrans
          (poly_add_zero q' F' N' _ pos.wk
            (poly_modMul_red q' F' R' S' N' G' d' _ _ hq.wk hF.wk hR.wk hG.wk))
      · have heq : ((k' ≐ m') :: Δ) ⊢[PRAAx] k' ≐ m' := Prf.hyp0
        have hmk' : ((k' ≐ m') :: Δ) ⊢[PRAAx] le m' k' :=
          le_congr (.eqRefl m') heq.eqSymm (le_refl m')
        have hprev := prt_encode_single_low q' F' R' S' N' G' d' f0' a' W' D' k' A' m'
          hq.wk hF.wk hR.wk hG.wk haN.wk hmk' hmD'.wk
        have h1eq : ((k' ≐ m') :: Δ) ⊢[PRAAx] eqb m' k' ≐ one := eqb_of_eq heq.eqSymm
        have hentA : ((k' ≐ m') :: Δ) ⊢[PRAAx]
            entry (polyTowerVecSingle q' F' N' D' k' A') m' ≐ A' :=
          (poly_towerVecSingle_at q' F' N' D' k' A' m' hm.andE₂.wk).eqTrans
            ((jet_scale_congr q' F' N' h1eq (.eqRefl A')).eqTrans hA.wk)
        have hterm : ((k' ≐ m') :: Δ) ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a'
              (entry (polyTowerVecSingle q' F' N' D' k' A') m'))
            (polyModPow q' F' R' S' N' G' d' f0' m') ≐
            polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' A')
              (polyModPow q' F' R' S' N' G' d' f0' k') :=
          poly_modMul_congr q' F' R' S' N' G' d'
            (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hentA)
            (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl f0') heq.eqSymm)
        exact (jet_add_congr q' F' N' hprev hterm).eqTrans
          (poly_zero_add q' F' N' _ pos.wk
            (poly_modMul_red q' F' R' S' N' G' d' _ _ hq.wk hF.wk hR.wk hG.wk))
  exact himp.impE (.andI hkm hmD)

/-- Zero-polynomial annihilation for `polyCompModFirstQuot`. -/
theorem poly_compMod_firstQuot_zero_poly [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d (jetZero q F N) A H m ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m N ⟶
      polyCompModFirstQuot q F R S N G d (jetZero q F N) A H m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyCompModFirstQuot, subst_jetZero]
    · ipra_enter [_h0] using [subst_polyCompModFirstQuot, subst_jetZero]
      exact poly_compMod_firstQuot_zero q F R S N G d (jetZero q F N) A H
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyCompModFirstQuot, subst_jetZero]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyCompModFirstQuot, subst_jetZero]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A, H]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hact0 : Δ ⊢[PRAAx] jetAct q' F' R' S' N' (entry (jetZero q' F' N') m')
          (polyModPowFirstQuot q' F' R' S' N' G' d' A' H' m') ≐ jetZero q' F' N' :=
        (jet_act_congr q' F' R' S' N' (jet_zero_at q' F' N' m' hm') (.eqRefl _)).eqTrans
          (poly_act_zero_coeff q' F' R' S' N' _)
      refine (poly_compMod_firstQuot_succ q' F' R' S' N' G' d' (jetZero q' F' N') A' H' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        ((jet_add_congr q' F' N' hprev hact0).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))).eqTrans ?_
      exact poly_mod_zero q' F' R' S' N' G' d' hq hF hR hG
  exact himp.impE hmN

/-- Coefficient-action linearity of `polyCompModFirstQuot` in `P`. -/
theorem poly_compMod_firstQuot_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c P A H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d (jetAct q F R S N c P) A H m ≐
      jetAct q F R S N c (polyCompModFirstQuot q F R S N G d P A H m) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le m N ⟶
      polyCompModFirstQuot q F R S N G d (jetAct q F R S N c P) A H m ≐
      jetAct q F R S N c (polyCompModFirstQuot q F R S N G d P A H m) := by
    ipra_induct m using [subst_polyCompModFirstQuot, subst_jetAct]
    · ipra_enter [_h0] with [pos] using [subst_polyCompModFirstQuot, subst_jetAct]
      exact (poly_compMod_firstQuot_zero q F R S N G d _ A H).eqTrans
        ((poly_act_zero_poly q F R S N c pos).eqSymm.eqTrans
          (jet_act_congr q F R S N (.eqRefl c)
            (poly_compMod_firstQuot_zero q F R S N G d P A H).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyCompModFirstQuot, subst_jetAct]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG] using [subst_polyCompModFirstQuot, subst_jetAct]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, c, P, A, H]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hact : Δ ⊢[PRAAx]
          jetAct q' F' R' S' N' (entry (jetAct q' F' R' S' N' c' P') m')
            (polyModPowFirstQuot q' F' R' S' N' G' d' A' H' m') ≐
          jetAct q' F' R' S' N' c'
            (jetAct q' F' R' S' N' (entry P' m') (polyModPowFirstQuot q' F' R' S' N' G' d' A' H' m')) :=
        (jet_act_congr q' F' R' S' N' (jet_act_at q' F' R' S' N' c' P' m' hm') (.eqRefl _)).eqTrans
          (jet_act_pair q' F' R' S' N' c' (entry P' m') _ hq hF hR).eqSymm
      refine (poly_compMod_firstQuot_succ q' F' R' S' N' G' d' _ A' H' m').eqTrans ?_
      refine (poly_mod_congr q' F' R' S' N' G' d'
        ((jet_add_congr q' F' N' hprev hact).eqTrans
          (poly_act_add_poly q' F' R' S' N' c' _ _ pos).eqSymm)).eqTrans ?_
      exact (poly_mod_act q' F' R' S' N' G' d' c' _ hq hF hR hG).eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl c')
          (poly_compMod_firstQuot_succ q' F' R' S' N' G' d' P' A' H' m').eqSymm)
  exact himp.impE hmN

/-- Single-step `E`-digit (`P mod f0`). -/
def polyTowerStepDigit (q F R S N f0 a P : PTm n) : PTm n :=
  polyMod q F R S N f0 a P
omit [Coefficients] in
ipra_subst polyTowerStepDigit [subst_polyMod]

/-- Single-step shifted remainder `Q_1` after recentering `W ≡ T + f0 · C (mod G)`. -/
def polyTowerStepNext (q F R S N G d f0 a W C P : PTm n) : PTm n :=
  let Q0 := polyModQuot q F R S N f0 a P
  let R0 := polyMod q F R S N f0 a P
  let H := polyNeg q F N (polyModMul q F R S N G d f0 C)
  let FQ := polyCompModFirstQuot q F R S N G d R0 W H a
  jetAdd q F N (polyMod q F R S N G d Q0)
    (polyModMul q F R S N G d (polyNeg q F N C) FQ)
omit [Coefficients] in
ipra_subst polyTowerStepNext [subst_polyModQuot, subst_polyMod, subst_polyNeg,
  subst_polyModMul, subst_polyCompModFirstQuot, subst_jetAdd]

theorem poly_towerStepDigit_congr (q F R S N f0 a : PTm n) {P P' : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] polyTowerStepDigit q F R S N f0 a P ≐ polyTowerStepDigit q F R S N f0 a P' :=
  poly_mod_congr q F R S N f0 a hP

theorem poly_towerStepNext_congr (q F R S N G d f0 a : PTm n) {W W' C C' P P' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hC : Γ ⊢[PRAAx] C ≐ C') (hP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] polyTowerStepNext q F R S N G d f0 a W C P ≐
      polyTowerStepNext q F R S N G d f0 a W' C' P' := by
  unfold polyTowerStepNext
  refine jet_add_congr q F N
    (poly_mod_congr q F R S N G d (poly_modQuot_congr q F R S N f0 a hP)) ?_
  refine poly_modMul_congr q F R S N G d (poly_neg_congr q F N hC) ?_
  exact poly_compMod_firstQuot_congr q F R S N G d
    (poly_mod_congr q F R S N f0 a hP) hW
    (poly_neg_congr q F N (poly_modMul_congr q F R S N G d (.eqRefl f0) hC))
    (.eqRefl a)

theorem poly_towerStepDigit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTowerStepDigit q F R S N f0 a P) a ≐
      polyTowerStepDigit q F R S N f0 a P :=
  poly_mod_trunc q F R S N f0 a P hq hF hR hf0

theorem poly_towerStepNext_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTowerStepNext q F R S N G d f0 a W C P) d ≐
      polyTowerStepNext q F R S N G d f0 a W C P :=
  poly_trunc_add q F N _ _ d (le_trans Common.one_le_two hq)
    (poly_mod_trunc q F R S N G d _ hq hF hR hG)
    (poly_modMul_trunc q F R S N G d _ _ hq hF hR hG)

theorem poly_towerStepDigit_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTowerStepDigit q F R S N f0 a (jetZero q F N) ≐ jetZero q F N :=
  poly_mod_zero q F R S N f0 a hq hF hR hf0

theorem poly_towerStepNext_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerStepNext q F R S N G d f0 a W C (jetZero q F N) ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  unfold polyTowerStepNext
  have hq0 : Γ ⊢[PRAAx] polyMod q F R S N G d (polyModQuot q F R S N f0 a (jetZero q F N)) ≐
      jetZero q F N :=
    (poly_mod_congr q F R S N G d (prt_modQuot_zero q F R S N f0 a hq hF hR hf0)).eqTrans
      (poly_mod_zero q F R S N G d hq hF hR hG)
  have hr0 := poly_mod_zero q F R S N f0 a hq hF hR hf0
  let H := polyNeg q F N (polyModMul q F R S N G d f0 C)
  have hfq0 : Γ ⊢[PRAAx] polyCompModFirstQuot q F R S N G d
      (polyMod q F R S N f0 a (jetZero q F N)) W H a ≐ jetZero q F N :=
    (poly_compMod_firstQuot_congr q F R S N G d hr0 (.eqRefl W) (.eqRefl H) (.eqRefl a)).eqTrans
      (poly_compMod_firstQuot_zero_poly q F R S N G d W H a hq hF hR hG haN)
  have hm0 : Γ ⊢[PRAAx] polyModMul q F R S N G d (polyNeg q F N C)
      (polyCompModFirstQuot q F R S N G d
        (polyMod q F R S N f0 a (jetZero q F N)) W H a) ≐ jetZero q F N :=
    (poly_modMul_congr q F R S N G d (.eqRefl (polyNeg q F N C)) hfq0).eqTrans
      (poly_modMul_zero_right q F R S N G d (polyNeg q F N C) hq hF hR hG)
  exact (jet_add_congr q F N hq0 hm0).eqTrans
    (poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N))

/-- Single recentering decomposition: any `P` of degree `< d` satisfies
`P ≡ ι_E(stepDigit P) + X · stepNext P (mod G, T^N)`. -/
theorem poly_towerStep_decomp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (had : Γ ⊢[PRAAx] le a d)
    (hN : Γ ⊢[PRAAx] le (two * d + succ a) N)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C d ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N (polyRamifiedIndet q F R S N G d)
      (polyModMul q F R S N G d f0 C))
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P d ≐ P) :
    Γ ⊢[PRAAx] P ≐ jetAdd q F N
      (polyTowerEmbed q F R S N G d W a (polyTowerStepDigit q F R S N f0 a P))
      (polyModMul q F R S N G d f0 (polyTowerStepNext q F R S N G d f0 a W C P)) := by
  have pos := le_trans Common.one_le_two hq
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prt_le_two_mul_of_add_one d (succ a) N hN
  have h2da : Γ ⊢[PRAAx] le (two * d + a) N := prt_le_two_mul_add_of_succ d a N hN
  let w0 := polyRamifiedIndet q F R S N G d
  let M := polyModMul q F R S N G d f0 C
  let H := polyNeg q F N M
  let R0 := polyMod q F R S N f0 a P
  let Q0 := polyModQuot q F R S N f0 a P
  let FQ := polyCompModFirstQuot q F R S N G d R0 W H a
  let T := polyModMul q F R S N G d (polyNeg q F N C) FQ
  have hw0_red : Γ ⊢[PRAAx] jetScale q F N one w0 ≐ w0 := poly_mod_red q F R S N G d _ hq hF hR hG
  have hM_red : Γ ⊢[PRAAx] jetScale q F N one M ≐ M := poly_modMul_red q F R S N G d f0 C hq hF hR hG
  have hC_red : Γ ⊢[PRAAx] jetScale q F N one C ≐ C := poly_red_of_trunc q F N C d pos hC
  have hP_red : Γ ⊢[PRAAx] jetScale q F N one P ≐ P := poly_red_of_trunc q F N P d pos hP
  have hW_red : Γ ⊢[PRAAx] jetScale q F N one W ≐ W := poly_red_of_trunc q F N W d pos hW
  have hR0_tr : Γ ⊢[PRAAx] polyTrunc q F N R0 a ≐ R0 := poly_mod_trunc q F R S N f0 a P hq hF hR hf0
  have hR0_d : Γ ⊢[PRAAx] polyTrunc q F N R0 d ≐ R0 :=
    poly_trunc_mono q F N R0 a d pos hR0_tr had
  have hw0_eq : Γ ⊢[PRAAx] w0 ≐ jetAdd q F N W H :=
    (poly_add_sub_cancel q F N w0 M pos hw0_red hM_red).eqSymm.eqTrans
      (poly_sub_congr q F N hW_cong.eqSymm (.eqRefl M))
  have hR0_ind : Γ ⊢[PRAAx] polyCompMod q F R S N G d R0 w0 a ≐ R0 := by
    refine (poly_compMod_mod_arg q F R S N G d R0 _ a hq hF hR hG).eqTrans ?_
    refine (poly_compMod_at_indet q F R S N G d R0 a hq hF hR hG hd h2da).eqTrans ?_
    refine (poly_mod_congr q F R S N G d hR0_tr).eqTrans ?_
    exact poly_mod_eq_self_of_trunc q F R S N G d R0 hq hF hR hG hR0_d
  have hHFQ : Γ ⊢[PRAAx] polyModMul q F R S N G d H FQ ≐ polyModMul q F R S N G d f0 T := by
    refine (poly_modMul_neg_left q F R S N G d M FQ hq hF hR hG hM_red).eqTrans ?_
    refine (poly_neg_congr q F N (poly_modMul_assoc q F R S N G d f0 C FQ hq hF hR hG h2d)).eqTrans ?_
    refine (poly_modMul_neg_right q F R S N G d f0 (polyModMul q F R S N G d C FQ)
      hq hF hR hG (poly_modMul_red q F R S N G d C FQ hq hF hR hG)).eqSymm.eqTrans ?_
    exact poly_modMul_congr q F R S N G d (.eqRefl f0)
      (poly_modMul_neg_left q F R S N G d C FQ hq hF hR hG hC_red).eqSymm
  have hsum_R0_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetAdd q F N (polyTowerEmbed q F R S N G d W a R0)
      (polyModMul q F R S N G d H FQ)) d ≐
      jetAdd q F N (polyTowerEmbed q F R S N G d W a R0) (polyModMul q F R S N G d H FQ) :=
    poly_trunc_add q F N _ _ d pos
      (poly_towerEmbed_trunc q F R S N G d W a R0 hq hF hR hG)
      (poly_modMul_trunc q F R S N G d H FQ hq hF hR hG)
  have hR0_split : Γ ⊢[PRAAx] R0 ≐ jetAdd q F N (polyTowerEmbed q F R S N G d W a R0)
      (polyModMul q F R S N G d f0 T) := by
    refine hR0_ind.eqSymm.eqTrans ?_
    refine (poly_compMod_congr q F R S N G d (.eqRefl R0) hw0_eq (.eqRefl a)).eqTrans ?_
    refine (poly_compMod_add_first q F R S N G d R0 W H a hq hF hR hG h2d).eqTrans ?_
    refine (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hsum_R0_tr).eqTrans ?_
    exact jet_add_congr q F N (.eqRefl _) hHFQ
  have hda : Γ ⊢[PRAAx] a + monus d a ≐ d := prt_add_monus a d had
  have hdN : Γ ⊢[PRAAx] le (a + monus d a) N := le_congr hda.eqSymm (.eqRefl N) (le_trans (le_add_right d d) (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * d ≐ d + d) (.eqRefl N) h2d))
  have hP_tr' : Γ ⊢[PRAAx] polyTrunc q F N P (a + monus d a) ≐ P :=
    (poly_trunc_congr q F N (.eqRefl P) hda).eqTrans hP
  have hQ0_tr : Γ ⊢[PRAAx] polyTrunc q F N Q0 (monus d a) ≐ Q0 :=
    poly_modQuot_trunc_of_trunc q F R S N f0 a P (monus d a) hq hF hR hf0 hP_tr' hdN
  have hQ0_d : Γ ⊢[PRAAx] polyTrunc q F N Q0 (d + zero) ≐ Q0 :=
    (poly_trunc_congr q F N (.eqRefl Q0) (add_zero d)).eqTrans
      (poly_trunc_mono q F N Q0 (monus d a) d pos hQ0_tr
        (prt_le_monus_of_add_eq a (monus d a) d hda))
  have hf0_d : Γ ⊢[PRAAx] polyTrunc q F N f0 (d + one) ≐ f0 :=
    poly_trunc_mono q F N f0 (succ a) (d + one) pos hf0.andE₂.andE₁
      (prt_le_add_one_of_le a d had)
  have hdeg_mul : Γ ⊢[PRAAx] le ((d + zero) + (d + one)) N :=
    prt_le_two_mul_add_two_mul_one d N (prt_le_two_mul_one_of_succ d a N hN)
  have hQ0_mod : Γ ⊢[PRAAx] polyMod q F R S N G d (jetMul q F R S N Q0 f0) ≐
      polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0) :=
    (poly_mod_mul_eq_modMul q F R S N G d Q0 f0 zero one hq hF hR hG hQ0_d hf0_d hdeg_mul).eqTrans
      ((poly_modMul_comm q F R S N G d Q0 f0 hq hF).eqTrans
        (poly_modMul_mod_right q F R S N G d f0 Q0 hq hF hR hG).eqSymm)
  have sp := poly_mod_spec q F R S N f0 a P hq hF hR hf0 hP_red
  have hP_mod : Γ ⊢[PRAAx] P ≐ jetAdd q F N (polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0))
      (polyMod q F R S N G d R0) := by
    refine (poly_mod_eq_self_of_trunc q F R S N G d P hq hF hR hG hP).eqSymm.eqTrans ?_
    refine (poly_mod_congr q F R S N G d sp.andE₂.andE₂).eqTrans ?_
    refine (poly_mod_add q F R S N G d (jetMul q F R S N Q0 f0) R0 hq hF hR hG).eqTrans ?_
    exact jet_add_congr q F N hQ0_mod (.eqRefl _)
  have hP2 : Γ ⊢[PRAAx] P ≐ jetAdd q F N (polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0))
      (jetAdd q F N (polyTowerEmbed q F R S N G d W a R0) (polyModMul q F R S N G d f0 T)) :=
    hP_mod.eqTrans (jet_add_congr q F N (.eqRefl _)
      ((poly_mod_eq_self_of_trunc q F R S N G d R0 hq hF hR hG hR0_d).eqTrans hR0_split))
  have hreass : Γ ⊢[PRAAx] jetAdd q F N (polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0))
      (jetAdd q F N (polyTowerEmbed q F R S N G d W a R0) (polyModMul q F R S N G d f0 T)) ≐
      jetAdd q F N (polyTowerEmbed q F R S N G d W a R0)
        (jetAdd q F N (polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0))
          (polyModMul q F R S N G d f0 T)) :=
    (jet_add_assoc q F N _ _ _ pos).eqSymm.eqTrans
      ((jet_add_congr q F N (jet_add_comm q F N _ _) (.eqRefl _)).eqTrans
        (jet_add_assoc q F N _ _ _ pos))
  have hfact : Γ ⊢[PRAAx] jetAdd q F N (polyModMul q F R S N G d f0 (polyMod q F R S N G d Q0))
      (polyModMul q F R S N G d f0 T) ≐
      polyModMul q F R S N G d f0 (jetAdd q F N (polyMod q F R S N G d Q0) T) :=
    (poly_modMul_add_right q F R S N G d f0 (polyMod q F R S N G d Q0) T hq hF hR hG).eqSymm
  exact hP2.eqTrans (hreass.eqTrans (jet_add_congr q F N (.eqRefl _) hfact))

private def polyTowerSweepData (q F R S N G d f0 a W C P : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S))
    (pairT (pairT (pairT N G) (pairT d f0)) (pairT (pairT a W) (pairT C P)))
omit [Coefficients] in
ipra_subst polyTowerSweepData

private def polyTowerSweepStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let rs := sndT (fstT (var 0))
  let body := sndT (var 0)
  let ng := fstT (fstT body)
  let df0 := sndT (fstT body)
  let CP := sndT (sndT body)
  polyMod (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT ng) (sndT ng) (fstT df0) (sndT CP)

private def polyTowerSweepStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let body := sndT (var 2)
  let ng := fstT (fstT body)
  let df0 := sndT (fstT body)
  let aW := fstT (sndT body)
  let C := fstT (sndT (sndT body))
  polyTowerStepNext (fstT qF) (sndT qF) (fstT rs) (sndT rs)
    (fstT ng) (sndT ng) (fstT df0) (sndT df0)
    (fstT aW) (sndT aW) C (var 1)

/-- Remainder after `j` recentering steps in `A = (R[T]/(T^N))/(G)`. -/
def polyTowerSweepRem (q F R S N G d f0 a W C P j : PTm n) : PTm n :=
  ap2 (rec2 polyTowerSweepStart polyTowerSweepStep) j
    (polyTowerSweepData q F R S N G d f0 a W C P)
omit [Coefficients] in
ipra_subst polyTowerSweepRem [subst_ap2, subst_polyTowerSweepData]

theorem poly_towerSweepRem_congr (q F R S N G d f0 a : PTm n) {W W' C C' P P' j j' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hC : Γ ⊢[PRAAx] C ≐ C')
    (hP : Γ ⊢[PRAAx] P ≐ P') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] polyTowerSweepRem q F R S N G d f0 a W C P j ≐
      polyTowerSweepRem q F R S N G d f0 a W' C' P' j' := by
  unfold polyTowerSweepRem polyTowerSweepData
  exact congrAp2 _ hj (Common.congrPairT (.eqRefl _)
    (Common.congrPairT (.eqRefl _)
      (Common.congrPairT (Common.congrPairT (.eqRefl a) hW) (Common.congrPairT hC hP))))

theorem poly_towerSweepRem_zero (q F R S N G d f0 a W C P : PTm n) :
    Γ ⊢[PRAAx] polyTowerSweepRem q F R S N G d f0 a W C P zero ≐ polyMod q F R S N G d P := by
  refine (rec2_zero polyTowerSweepStart polyTowerSweepStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerSweepStart (polyTowerSweepData q F R S N G d f0 a W C P) ≐ _
  ipra_eval [inst1, polyTowerSweepStart, polyTowerSweepData, subst_polyMod]

theorem poly_towerSweepRem_succ (q F R S N G d f0 a W C P j : PTm n) :
    Γ ⊢[PRAAx] polyTowerSweepRem q F R S N G d f0 a W C P (succ j) ≐
      polyTowerStepNext q F R S N G d f0 a W C (polyTowerSweepRem q F R S N G d f0 a W C P j) := by
  refine (rec2_succ polyTowerSweepStart polyTowerSweepStep j _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerSweepStep j
    (polyTowerSweepRem q F R S N G d f0 a W C P j)
    (polyTowerSweepData q F R S N G d f0 a W C P) ≐ _
  ipra_eval [polyTowerSweepStep, polyTowerSweepData, subst_polyTowerStepNext]

theorem poly_towerSweepRem_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C P j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTowerSweepRem q F R S N G d f0 a W C P j) d ≐
      polyTowerSweepRem q F R S N G d f0 a W C P j := by
  ipra_cases (zero_or_succ j) as [hj0, hjs] with [hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_towerSweepRem_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl C) (.eqRefl P) hj0).eqTrans
        (poly_towerSweepRem_zero q F R S N G d f0 a W C P)) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d P hq hF hR hG).eqTrans
      ((poly_towerSweepRem_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl C) (.eqRefl P) hj0).eqTrans
        (poly_towerSweepRem_zero q F R S N G d f0 a W C P)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_towerSweepRem_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl C) (.eqRefl P) hjs).eqTrans
        (poly_towerSweepRem_succ q F R S N G d f0 a W C P (pred j))) (.eqRefl d)).eqTrans ?_
    exact (poly_towerStepNext_trunc q F R S N G d f0 a W C _ hq hF hR hG).eqTrans
      ((poly_towerSweepRem_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl C) (.eqRefl P) hjs).eqTrans
        (poly_towerSweepRem_succ q F R S N G d f0 a W C P (pred j))).eqSymm

theorem poly_towerSweepRem_zero_poly [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerSweepRem q F R S N G d f0 a W C (jetZero q F N) j ≐ jetZero q F N := by
  ipra_induct j using [subst_polyTowerSweepRem, subst_jetZero]
  · exact (poly_towerSweepRem_zero q F R S N G d f0 a W C (jetZero q F N)).eqTrans
      (poly_mod_zero q F R S N G d hq hF hR hG)
  · ipra_step [ih] with [hq, hF, hR, hG, hf0, haN] using [subst_polyTowerSweepRem, subst_jetZero]
    ipra_scope j' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, C]
    exact (poly_towerSweepRem_succ q' F' R' S' N' G' d' f0' a' W' C' (jetZero q' F' N') j').eqTrans
      ((poly_towerStepNext_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W') (.eqRefl C') ih).eqTrans
        (poly_towerStepNext_zero q' F' R' S' N' G' d' f0' a' W' C' hq hF hR hG hf0 haN))

private def polyTowerSweepVecBody : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let body := sndT (var 1)
  let ng := fstT (fstT body)
  let df0 := sndT (fstT body)
  let aW := fstT (sndT body)
  let CP := sndT (sndT body)
  polyTowerStepDigit (fstT qF) (sndT qF) (fstT rs) (sndT rs)
    (fstT ng) (sndT df0) (fstT aW)
    (polyTowerSweepRem (fstT qF) (sndT qF) (fstT rs) (sndT rs)
      (fstT ng) (sndT ng) (fstT df0) (sndT df0)
      (fstT aW) (sndT aW) (fstT CP) (sndT CP) (var 0))

/-- Length-`D` coordinate vector produced by one sweep of `f0`-recentering. -/
def polyTowerSweepVec (q F R S N G d f0 a W C P D : PTm n) : PTm n :=
  sequence polyTowerSweepVecBody D (polyTowerSweepData q F R S N G d f0 a W C P)
omit [Coefficients] in
ipra_subst polyTowerSweepVec [subst_sequence, subst_polyTowerSweepData]

theorem poly_towerSweepVec_congr (q F R S N G d f0 a D : PTm n)
    {W W' C C' P P' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hC : Γ ⊢[PRAAx] C ≐ C') (hP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] polyTowerSweepVec q F R S N G d f0 a W C P D ≐
      polyTowerSweepVec q F R S N G d f0 a W' C' P' D := by
  unfold polyTowerSweepVec Foundations.MasterCertificate.sequence polyTowerSweepData
  exact Common.congrPairT (.eqRefl D) (congrAp2 _ (.eqRefl D)
    (Common.congrPairT (.eqRefl _)
      (Common.congrPairT (.eqRefl _)
        (Common.congrPairT (Common.congrPairT (.eqRefl a) hW) (Common.congrPairT hC hP)))))

theorem poly_towerSweepVec_at (q F R S N G d f0 a W C P D j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerSweepVec q F R S N G d f0 a W C P D) j ≐
      polyTowerStepDigit q F R S N f0 a (polyTowerSweepRem q F R S N G d f0 a W C P j) := by
  refine (sequence_decode polyTowerSweepVecBody hj).eqTrans ?_
  ipra_eval [polyTowerSweepVecBody, polyTowerSweepData, subst_polyTowerStepDigit,
    subst_polyTowerSweepRem]

theorem poly_towerSweepVec_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C P D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerSweepVec q F R S N G d f0 a W C P D) := by
  ipra_enter [hj] with [hq, hF, hR, hf0] using
    [subst_polyTowerVecTruncFm, subst_polyTowerSweepVec, subst_polyTrunc, subst_entry]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, C, P, D]
  exact (poly_trunc_congr q' F' N'
    (poly_towerSweepVec_at q' F' R' S' N' G' d' f0' a' W' C' P' D' j hj) (.eqRefl a')).eqTrans
    ((poly_towerStepDigit_trunc q' F' R' S' N' f0' a' _ hq hF hR hf0).eqTrans
      (poly_towerSweepVec_at q' F' R' S' N' G' d' f0' a' W' C' P' D' j hj).eqSymm)

theorem poly_towerSweepVec_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D (polyTowerSweepVec q F R S N G d f0 a W C (jetZero q F N) D) := by
  ipra_enter [hj] with [hq, hF, hR, hG, hf0, haN] using
    [subst_polyTowerVecZeroFm, subst_polyTowerSweepVec, subst_entry, subst_jetZero]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, C, D]
  exact (poly_towerSweepVec_at q' F' R' S' N' G' d' f0' a' W' C' (jetZero q' F' N') D' j hj).eqTrans
    ((poly_towerStepDigit_congr q' F' R' S' N' f0' a'
      (poly_towerSweepRem_zero_poly q' F' R' S' N' G' d' f0' a' W' C' j hq hF hR hG hf0 haN)).eqTrans
      (poly_towerStepDigit_zero q' F' R' S' N' f0' a' hq hF hR hf0))

/-- Partial sweep invariant for `m ≤ D`:
`polyMod G d P ≡ Φ(sweepVec, m) + X^m · sweepRem(m) (mod G, T^N)`. -/
theorem poly_towerSweep_reconstruct [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W C P D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (had : Γ ⊢[PRAAx] le a d)
    (hN : Γ ⊢[PRAAx] le (two * d + succ a) N)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C d ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N (polyRamifiedIndet q F R S N G d)
      (polyModMul q F R S N G d f0 C))
    (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyMod q F R S N G d P ≐ jetAdd q F N
      (polyTowerEncode q F R S N G d f0 a W (polyTowerSweepVec q F R S N G d f0 a W C P D) m)
      (polyModMul q F R S N G d (polyModPow q F R S N G d f0 m)
        (polyTowerSweepRem q F R S N G d f0 a W C P m)) := by
  have pos := le_trans Common.one_le_two hq
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prt_le_two_mul_of_add_one d (succ a) N hN
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyMod q F R S N G d P ≐ jetAdd q F N
        (polyTowerEncode q F R S N G d f0 a W (polyTowerSweepVec q F R S N G d f0 a W C P D) m)
        (polyModMul q F R S N G d (polyModPow q F R S N G d f0 m)
          (polyTowerSweepRem q F R S N G d f0 a W C P m)) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerSweepVec, subst_polyTowerSweepRem,
      subst_polyModMul, subst_polyModPow, subst_polyMod, subst_jetAdd]
    · ipra_enter [_h0] with [pos, hq, hF, hR, hG, hd] using
        [subst_polyTowerEncode, subst_polyTowerSweepVec, subst_polyTowerSweepRem,
          subst_polyModMul, subst_polyModPow, subst_polyMod, subst_jetAdd]
      have hrem0 : _ ⊢[PRAAx] polyModMul q F R S N G d (polyModPow q F R S N G d f0 zero)
          (polyTowerSweepRem q F R S N G d f0 a W C P zero) ≐ polyMod q F R S N G d P :=
        (poly_modMul_congr q F R S N G d (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)
          (poly_towerSweepRem_zero q F R S N G d f0 a W C P)).eqTrans
          ((poly_modMul_unit_left q F R S N G d _ hq hF hR hG hd).eqTrans
            (poly_mod_idemp q F R S N G d P hq hF hR hG))
      exact (poly_zero_add q F N _ pos (poly_mod_red q F R S N G d P hq hF hR hG)).eqSymm.eqTrans
        (jet_add_congr q F N (poly_towerEncode_zero q F R S N G d f0 a W _).eqSymm hrem0.eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hf0, had, hN, hW, hC, hW_cong] using
        [subst_polyTowerEncode, subst_polyTowerSweepVec, subst_polyTowerSweepRem,
          subst_polyModMul, subst_polyModPow, subst_polyMod, subst_jetAdd]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, hd, h2d, hf0, had, hN, hW, hC, hW_cong] using
        [subst_polyTowerEncode, subst_polyTowerSweepVec, subst_polyTowerSweepRem,
          subst_polyModMul, subst_polyModPow, subst_polyMod, subst_jetAdd]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, C, P, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      let sv := polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' P' D'
      let sr := polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' P' m'
      have hsr_tr := poly_towerSweepRem_trunc q' F' R' S' N' G' d' f0' a' W' C' P' m' hq hF hR hG
      have hstep := poly_towerStep_decomp q' F' R' S' N' G' d' f0' a' W' C' sr
        hq hF hR hG hd hf0 had hN hW hC hW_cong hsr_tr
      have hdig := poly_towerSweepVec_at q' F' R' S' N' G' d' f0' a' W' C' P' D' m' hm'
      have hsr_succ : Δ ⊢[PRAAx] _ :=
        (poly_towerSweepRem_succ q' F' R' S' N' G' d' f0' a' W' C' P' m').eqSymm
      have hstep' : Δ ⊢[PRAAx] sr ≐ jetAdd q' F' N'
          (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry sv m'))
          (polyModMul q' F' R' S' N' G' d' f0'
            (polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' P' (succ m'))) :=
        hstep.eqTrans (jet_add_congr q' F' N'
          (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hdig.eqSymm)
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl f0') hsr_succ))
      have hmul_split : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' f0' m') sr ≐
          jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry sv m'))
              (polyModPow q' F' R' S' N' G' d' f0' m'))
            (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' f0' (succ m'))
              (polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' P' (succ m'))) := by
        refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _) hstep').eqTrans ?_
        refine (poly_modMul_add_right q' F' R' S' N' G' d' _ _ _ hq hF hR hG).eqTrans ?_
        exact jet_add_congr q' F' N'
          (poly_modMul_comm q' F' R' S' N' G' d' _ _ hq hF)
          ((poly_modMul_assoc q' F' R' S' N' G' d' _ f0' _ hq hF hR hG h2d).eqSymm.eqTrans
            (poly_modMul_congr q' F' R' S' N' G' d'
              (poly_modPow_succ q' F' R' S' N' G' d' f0' m').eqSymm (.eqRefl _)))
      refine hprev.eqTrans ?_
      refine (jet_add_congr q' F' N' (.eqRefl _) hmul_split).eqTrans ?_
      refine (jet_add_assoc q' F' N' _ _ _ pos).eqSymm.eqTrans ?_
      exact jet_add_congr q' F' N'
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' sv m').eqSymm (.eqRefl _)
  exact himp.impE hmD

/-- Full single sweep inside `A = (R[T]/(T^N)) / (f0^D - z · U0)`:
`polyMod G d P ≡ Φ(sweepVec, D) + z · (U0 · sweepRem(D)) (mod G, T^N)`. -/
theorem poly_towerSweep_decomp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 W C P D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyMod q F R S N G d P ≐ jetAdd q F N
      (polyTowerEncode q F R S N G d f0 a W (polyTowerSweepVec q F R S N G d f0 a W C P D) D)
      (jetAct q F R S N z (polyModMul q F R S N G d U0
        (polyTowerSweepRem q F R S N G d f0 a W C P D))) := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prt_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prt_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prt_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hrec := poly_towerSweep_reconstruct q F R S N G d f0 a W C P D D
    hq hF hR hG hd hf0 haD hN hW hC hW_cong (le_refl D)
  have htop := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN1
  refine hrec.eqTrans ?_
  refine jet_add_congr q F N (.eqRefl _) ?_
  exact (poly_modMul_congr q F R S N G d htop (.eqRefl _)).eqTrans
    (poly_modMul_act_left q F R S N G d z U0 _ hq hF hR hG)

private def polyTowerDecodeData (q F R S N G d f0 a z U0 W C P D : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d f0)))
        (pairT (pairT (pairT a z) (pairT U0 W)) (pairT C (pairT P D)))
omit [Coefficients] in
ipra_subst polyTowerDecodeData

private def polyTowerDecodeStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let ng := fstT (sndT L)
  let df0 := sndT (sndT L)
  let R1 := sndT (var 0)
  let PD := sndT (sndT R1)
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let P := fstT PD
  let D := sndT PD
  pairT (polyTowerVecZero q F N D) (polyMod q F R S N G d P)

private def polyTowerDecodeStep : PTm 3 :=
  let L := fstT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let ng := fstT (sndT L)
  let df0 := sndT (sndT L)
  let R1 := sndT (var 2)
  let az := fstT (fstT R1)
  let UW := sndT (fstT R1)
  let C := fstT (sndT R1)
  let D := sndT (sndT (sndT R1))
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let f0 := sndT df0
  let a := fstT az
  let z := sndT az
  let U0 := fstT UW
  let W := sndT UW
  let acc := fstT (var 1)
  let rem := sndT (var 1)
  let sv := polyTowerSweepVec q F R S N G d f0 a W C rem D
  let sr := polyTowerSweepRem q F R S N G d f0 a W C rem D
  let acc' := polyTowerVecAdd q F N D acc
    (polyTowerVecAct q F R S N (coeffPower q F R S z (var 0)) D sv)
  let rem' := polyModMul q F R S N G d U0 sr
  pairT acc' rem'

private def polyTowerDecodePair (q F R S N G d f0 a z U0 W C P D s : PTm n) : PTm n :=
  ap2 (rec2 polyTowerDecodeStart polyTowerDecodeStep) s
    (polyTowerDecodeData q F R S N G d f0 a z U0 W C P D)
omit [Coefficients] in
ipra_subst polyTowerDecodePair [subst_ap2, subst_polyTowerDecodeData]

/-- Constructive `z`-adic Nakayama coefficient decoder `Ψ(P) ∈ E^D` at precision `s`. -/
def polyTowerDecode (q F R S N G d f0 a z U0 W C P D s : PTm n) : PTm n :=
  fstT (polyTowerDecodePair q F R S N G d f0 a z U0 W C P D s)
omit [Coefficients] in
ipra_subst polyTowerDecode [subst_polyTowerDecodePair]

/-- Residual `rem_s` maintained alongside `polyTowerDecode`:
`P ≡ Φ(Ψ_s(P)) + z^s · rem_s (mod G, T^N)`. -/
def polyTowerDecodeRem (q F R S N G d f0 a z U0 W C P D s : PTm n) : PTm n :=
  sndT (polyTowerDecodePair q F R S N G d f0 a z U0 W C P D s)
omit [Coefficients] in
ipra_subst polyTowerDecodeRem [subst_polyTowerDecodePair]

theorem poly_towerDecode_congr (q F R S N G d f0 a z D : PTm n)
    {U0 U0' W W' C C' P P' s s' : PTm n}
    (hU0 : Γ ⊢[PRAAx] U0 ≐ U0') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hC : Γ ⊢[PRAAx] C ≐ C') (hP : Γ ⊢[PRAAx] P ≐ P') (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] polyTowerDecode q F R S N G d f0 a z U0 W C P D s ≐
      polyTowerDecode q F R S N G d f0 a z U0' W' C' P' D s' := by
  unfold polyTowerDecode polyTowerDecodePair polyTowerDecodeData
  exact congrFst (congrAp2 _ hs (Common.congrPairT (.eqRefl _)
    (Common.congrPairT (Common.congrPairT (.eqRefl _) (Common.congrPairT hU0 hW))
      (Common.congrPairT hC (Common.congrPairT hP (.eqRefl D))))))

theorem poly_towerDecodeRem_congr (q F R S N G d f0 a z D : PTm n)
    {U0 U0' W W' C C' P P' s s' : PTm n}
    (hU0 : Γ ⊢[PRAAx] U0 ≐ U0') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hC : Γ ⊢[PRAAx] C ≐ C') (hP : Γ ⊢[PRAAx] P ≐ P') (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s ≐
      polyTowerDecodeRem q F R S N G d f0 a z U0' W' C' P' D s' := by
  unfold polyTowerDecodeRem polyTowerDecodePair polyTowerDecodeData
  exact congrSnd (congrAp2 _ hs (Common.congrPairT (.eqRefl _)
    (Common.congrPairT (Common.congrPairT (.eqRefl _) (Common.congrPairT hU0 hW))
      (Common.congrPairT hC (Common.congrPairT hP (.eqRefl D))))))

private theorem prt_decodePair_zero (q F R S N G d f0 a z U0 W C P D : PTm n) :
    Γ ⊢[PRAAx] polyTowerDecodePair q F R S N G d f0 a z U0 W C P D zero ≐
      pairT (polyTowerVecZero q F N D) (polyMod q F R S N G d P) := by
  refine (rec2_zero polyTowerDecodeStart polyTowerDecodeStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerDecodeStart
    (polyTowerDecodeData q F R S N G d f0 a z U0 W C P D) ≐ _
  ipra_eval [inst1, polyTowerDecodeStart, polyTowerDecodeData, subst_polyTowerVecZero, subst_polyMod]

private theorem prt_decodePair_succ (q F R S N G d f0 a z U0 W C P D s : PTm n) :
    let acc := polyTowerDecode q F R S N G d f0 a z U0 W C P D s
    let rem := polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s
    let sv := polyTowerSweepVec q F R S N G d f0 a W C rem D
    let sr := polyTowerSweepRem q F R S N G d f0 a W C rem D
    Γ ⊢[PRAAx] polyTowerDecodePair q F R S N G d f0 a z U0 W C P D (succ s) ≐
      pairT (polyTowerVecAdd q F N D acc
        (polyTowerVecAct q F R S N (coeffPower q F R S z s) D sv))
        (polyModMul q F R S N G d U0 sr) := by
  refine (rec2_succ polyTowerDecodeStart polyTowerDecodeStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerDecodeStep s
    (polyTowerDecodePair q F R S N G d f0 a z U0 W C P D s)
    (polyTowerDecodeData q F R S N G d f0 a z U0 W C P D) ≐ _
  ipra_eval [polyTowerDecodeStep, polyTowerDecodeData, subst_polyTowerVecAdd,
    subst_polyTowerVecAct, subst_coeffPower, subst_polyTowerSweepVec, subst_polyTowerSweepRem,
    subst_polyModMul, polyTowerDecode, polyTowerDecodeRem]

theorem poly_towerDecode_zero_step (q F R S N G d f0 a z U0 W C P D : PTm n) :
    Γ ⊢[PRAAx] polyTowerDecode q F R S N G d f0 a z U0 W C P D zero ≐
      polyTowerVecZero q F N D :=
  (congrFst (prt_decodePair_zero q F R S N G d f0 a z U0 W C P D)).eqTrans (fst_pair _ _)

theorem poly_towerDecodeRem_zero_step (q F R S N G d f0 a z U0 W C P D : PTm n) :
    Γ ⊢[PRAAx] polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D zero ≐
      polyMod q F R S N G d P :=
  (congrSnd (prt_decodePair_zero q F R S N G d f0 a z U0 W C P D)).eqTrans (snd_pair _ _)

theorem poly_towerDecode_succ_step (q F R S N G d f0 a z U0 W C P D s : PTm n) :
    let acc := polyTowerDecode q F R S N G d f0 a z U0 W C P D s
    let rem := polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s
    let sv := polyTowerSweepVec q F R S N G d f0 a W C rem D
    Γ ⊢[PRAAx] polyTowerDecode q F R S N G d f0 a z U0 W C P D (succ s) ≐
      polyTowerVecAdd q F N D acc (polyTowerVecAct q F R S N (coeffPower q F R S z s) D sv) :=
  (congrFst (prt_decodePair_succ q F R S N G d f0 a z U0 W C P D s)).eqTrans (fst_pair _ _)

theorem poly_towerDecodeRem_succ_step (q F R S N G d f0 a z U0 W C P D s : PTm n) :
    let rem := polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s
    let sr := polyTowerSweepRem q F R S N G d f0 a W C rem D
    Γ ⊢[PRAAx] polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D (succ s) ≐
      polyModMul q F R S N G d U0 sr :=
  (congrSnd (prt_decodePair_succ q F R S N G d f0 a z U0 W C P D s)).eqTrans (snd_pair _ _)

/-- Reduction mod `G` does not alter `polyTowerDecode`. -/
theorem poly_towerDecode_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a z U0 W C P D s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTowerDecode q F R S N G d f0 a z U0 W C (polyMod q F R S N G d P) D s ≐
      polyTowerDecode q F R S N G d f0 a z U0 W C P D s := by
  have h0 : Γ ⊢[PRAAx]
      polyTowerDecodePair q F R S N G d f0 a z U0 W C (polyMod q F R S N G d P) D s ≐
      polyTowerDecodePair q F R S N G d f0 a z U0 W C P D s := by
    ipra_induct s using [subst_polyTowerDecodePair, subst_polyMod]
    · exact (prt_decodePair_zero q F R S N G d f0 a z U0 W C (polyMod q F R S N G d P) D).eqTrans
        ((Common.congrPairT (.eqRefl _) (poly_mod_idemp q F R S N G d P hq hF hR hG)).eqTrans
          (prt_decodePair_zero q F R S N G d f0 a z U0 W C P D).eqSymm)
    · ipra_step [ih] with [hq, hF, hR, hG] using [subst_polyTowerDecodePair, subst_polyMod]
      ipra_scope s' sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, P, D]
      have hacc : Δ ⊢[PRAAx]
          polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s' ≐
          polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s' :=
        congrFst ih
      have hrem : Δ ⊢[PRAAx]
          polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s' ≐
          polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s' :=
        congrSnd ih
      have hsv : Δ ⊢[PRAAx]
          polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C'
            (polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s') D' ≐
          polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C'
            (polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s') D' :=
        poly_towerSweepVec_congr q' F' R' S' N' G' d' f0' a' D' (.eqRefl W') (.eqRefl C') hrem
      have hsr : Δ ⊢[PRAAx]
          polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C'
            (polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s') D' ≐
          polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C'
            (polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s') D' :=
        poly_towerSweepRem_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W') (.eqRefl C') hrem (.eqRefl D')
      let rem1 := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s'
      let rem2 := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
      let acc1 := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' (polyMod q' F' R' S' N' G' d' P') D' s'
      let acc2 := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
      let sv1 := polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' rem1 D'
      let sv2 := polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' rem2 D'
      let sr1 := polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' rem1 D'
      let sr2 := polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' rem2 D'
      let act1 := polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') D' sv1
      let act2 := polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') D' sv2
      have hact_c : Δ ⊢[PRAAx] act1 ≐ act2 := by
        unfold act1 act2 polyTowerVecAct Foundations.MasterCertificate.sequence
        exact Common.congrPairT (.eqRefl D') (congrAp2 _ (.eqRefl D')
          (Common.congrPairT (.eqRefl _)
            (Common.congrPairT (.eqRefl N') (Common.congrPairT (.eqRefl _) hsv))))
      have hacc_c : Δ ⊢[PRAAx]
          polyTowerVecAdd q' F' N' D' acc1 act1 ≐ polyTowerVecAdd q' F' N' D' acc2 act2 := by
        unfold polyTowerVecAdd Foundations.MasterCertificate.sequence
        exact Common.congrPairT (.eqRefl D') (congrAp2 _ (.eqRefl D')
          (Common.congrPairT (.eqRefl q')
            (Common.congrPairT (.eqRefl F') (Common.congrPairT (.eqRefl N') (Common.congrPairT hacc hact_c)))))
      have hrem_c : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' U0' sr1 ≐ polyModMul q' F' R' S' N' G' d' U0' sr2 :=
        poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl U0') hsr
      exact (prt_decodePair_succ q' F' R' S' N' G' d' f0' a' z' U0' W' C'
          (polyMod q' F' R' S' N' G' d' P') D' s').eqTrans
        ((Common.congrPairT hacc_c hrem_c).eqTrans
          (prt_decodePair_succ q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s').eqSymm)
  exact congrFst h0

private theorem prt_decode_entry_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a z U0 W C P D s j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx]
      polyTrunc q F N (entry (polyTowerDecode q F R S N G d f0 a z U0 W C P D s) j) a ≐
      entry (polyTowerDecode q F R S N G d f0 a z U0 W C P D s) j := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_polyTrunc, subst_entry, subst_polyTowerDecode]
  · have h0 : Γ ⊢[PRAAx] entry (polyTowerDecode q F R S N G d f0 a z U0 W C P D zero) j ≐
        jetZero q F N :=
      (entry_congr (poly_towerDecode_zero_step q F R S N G d f0 a z U0 W C P D) (.eqRefl j)).eqTrans
        (poly_towerVecZero_at q F N D j hj)
    exact (poly_trunc_congr q F N h0 (.eqRefl a)).eqTrans
      ((poly_trunc_zero q F N a pos).eqTrans h0.eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hf0, hj] using
      [subst_polyTrunc, subst_entry, subst_polyTowerDecode]
    ipra_scope s' sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, P, D, j]
    let acc := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
    let rem := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
    let sv := polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' rem D'
    let act := polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') D' sv
    have heq : Δ ⊢[PRAAx]
        entry (polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' (succ s')) j' ≐
        jetAdd q' F' N' (entry acc j') (entry act j') :=
      (entry_congr (poly_towerDecode_succ_step q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s')
        (.eqRefl j')).eqTrans (poly_towerVecAdd_at q' F' N' D' acc act j' hj)
    have hsv_eq : Δ ⊢[PRAAx] entry sv j' ≐
        polyTowerStepDigit q' F' R' S' N' f0' a'
          (polyTowerSweepRem q' F' R' S' N' G' d' f0' a' W' C' rem j') :=
      poly_towerSweepVec_at q' F' R' S' N' G' d' f0' a' W' C' rem D' j' hj
    have hsv_j : Δ ⊢[PRAAx] polyTrunc q' F' N' (entry sv j') a' ≐ entry sv j' :=
      (poly_trunc_congr q' F' N' hsv_eq (.eqRefl a')).eqTrans
        ((poly_towerStepDigit_trunc q' F' R' S' N' f0' a' _ hq hF hR hf0).eqTrans hsv_eq.eqSymm)
    have hact_j : Δ ⊢[PRAAx] polyTrunc q' F' N' (entry act j') a' ≐ entry act j' :=
      (poly_trunc_congr q' F' N'
        (poly_towerVecAct_at q' F' R' S' N' _ D' sv j' hj) (.eqRefl a')).eqTrans
        ((poly_trunc_act q' F' R' S' N' _ (entry sv j') a' pos hsv_j).eqTrans
          (poly_towerVecAct_at q' F' R' S' N' _ D' sv j' hj).eqSymm)
    exact (poly_trunc_congr q' F' N' heq (.eqRefl a')).eqTrans
      ((poly_trunc_add q' F' N' (entry acc j') (entry act j') a' pos ih hact_j).eqTrans heq.eqSymm)

/-- Every digit produced by `polyTowerDecode` is truncated `< a`, and `rem_s` is truncated `< d`. -/
theorem poly_towerDecode_digits_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a z U0 W C P D s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx]
      polyTowerVecTruncFm q F N a D (polyTowerDecode q F R S N G d f0 a z U0 W C P D s) ⋏
      polyTrunc q F N (polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s) d ≐
        polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s := by
  have pos := le_trans Common.one_le_two hq
  have hrem_tr : Γ ⊢[PRAAx]
      polyTrunc q F N (polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s) d ≐
        polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s := by
    ipra_cases (zero_or_succ s) as [hz, hs] with [pos, hq, hF, hR, hG]
    · have hrc := poly_towerDecodeRem_congr q F R S N G d f0 a z D
        (.eqRefl U0) (.eqRefl W) (.eqRefl C) (.eqRefl P) hz
      exact (poly_trunc_congr q F N (hrc.eqTrans (poly_towerDecodeRem_zero_step q F R S N G d f0 a z U0 W C P D))
        (.eqRefl d)).eqTrans
        ((poly_mod_trunc q F R S N G d P hq hF hR hG).eqTrans
          (hrc.eqTrans (poly_towerDecodeRem_zero_step q F R S N G d f0 a z U0 W C P D)).eqSymm)
    · have hrc := poly_towerDecodeRem_congr q F R S N G d f0 a z D
        (.eqRefl U0) (.eqRefl W) (.eqRefl C) (.eqRefl P) hs
      exact (poly_trunc_congr q F N (hrc.eqTrans
          (poly_towerDecodeRem_succ_step q F R S N G d f0 a z U0 W C P D (pred s))) (.eqRefl d)).eqTrans
        ((poly_modMul_trunc q F R S N G d U0 _ hq hF hR hG).eqTrans
          (hrc.eqTrans (poly_towerDecodeRem_succ_step q F R S N G d f0 a z U0 W C P D (pred s))).eqSymm)
  have hacc_tr : Γ ⊢[PRAAx]
      polyTowerVecTruncFm q F N a D (polyTowerDecode q F R S N G d f0 a z U0 W C P D s) := by
    ipra_enter [hj] with [hq, hF, hR, hf0] using
      [subst_polyTowerVecTruncFm, subst_polyTowerDecode, subst_polyTrunc, subst_entry]
    ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, P, D, s]
    exact prt_decode_entry_trunc q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s' j
      hq hF hR hf0 hj
  exact .andI hacc_tr hrem_tr

/-- Joint `z`-adic Nakayama invariant at step `s`:
`polyMod G d P ≡ Φ(Ψ_s(P), D) + z^s · rem_s (mod G, T^N)`. -/
theorem poly_towerDecode_invariant [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 W C P D s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyMod q F R S N G d P ≐ jetAdd q F N
      (polyTowerEncode q F R S N G d f0 a W (polyTowerDecode q F R S N G d f0 a z U0 W C P D s) D)
      (jetAct q F R S N (coeffPower q F R S z s) (polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D s)) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prt_mul_le_self_left a D hD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prt_lt_of_two_mul_add_one d N (prt_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  dsimp only [G, d] at hG ⊢
  ipra_induct s using [subst_polyMod, subst_jetAdd, subst_polyTowerEncode,
    subst_polyTowerDecode, subst_jetAct, subst_coeffPower, subst_polyTowerDecodeRem,
    subst_polyRamifiedMod, PTm.subst_mul]
  · have hacc0 : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W
        (polyTowerDecode q F R S N G d f0 a z U0 W C P D zero) D ≐ jetZero q F N := by
      refine poly_towerEncode_zero_of_entries q F R S N G d f0 a W _ D D
        hq hF hR hG haN (le_refl D) ?_
      ipra_enter [hj] using [subst_polyTowerVecZeroFm, subst_entry, subst_polyTowerDecode, subst_jetZero]
      ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, P, D]
      exact (entry_congr (poly_towerDecode_zero_step q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D')
        (.eqRefl j)).eqTrans (poly_towerVecZero_at q' F' N' D' j hj)
    have hrem0 : Γ ⊢[PRAAx] jetAct q F R S N (coeffPower q F R S z zero)
        (polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D zero) ≐ polyMod q F R S N G d P :=
      (jet_act_congr q F R S N (coeff_power_zero q F R S z)
        (poly_towerDecodeRem_zero_step q F R S N G d f0 a z U0 W C P D)).eqTrans
        ((poly_act_unit_coeff q F R S N _ hq hF hR).eqTrans
          (poly_mod_red q F R S N G d P hq hF hR hG))
    exact (poly_zero_add q F N _ pos (poly_mod_red q F R S N G d P hq hF hR hG)).eqSymm.eqTrans
      (jet_add_congr q F N hacc0.eqSymm hrem0.eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hf0, ha, hD, haN, hU0, hN, hW, hC, hW_cong] using
      [subst_polyMod, subst_jetAdd, subst_polyTowerEncode, subst_polyTowerDecode,
        subst_jetAct, subst_coeffPower, subst_polyTowerDecodeRem, subst_polyRamifiedMod,
        PTm.subst_mul, subst_polyMonic, subst_polyTrunc, subst_polyRamifiedIndet, subst_polyModMul]
    ipra_scope s' sh Δ shifting [q, F, R, S, N, f0, a, z, U0, W, C, P, D]
    let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
    let d' := a' * D'
    let acc := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
    let rem := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
    let sv := polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' rem D'
    let rem' := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' (succ s')
    let acc' := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' (succ s')
    have hrem_tr : Δ ⊢[PRAAx] polyTrunc q' F' N' rem d' ≐ rem :=
      (poly_towerDecode_digits_trunc q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s'
        hq hF hR hG hf0).andE₂
    have hsweep := poly_towerSweep_decomp q' F' R' S' N' f0' a' z' U0' W' C' rem D'
      hq hF hR hf0 ha hD hU0 hN hW hC hW_cong
    have hrem_eq : Δ ⊢[PRAAx] rem ≐ jetAdd q' F' N'
        (polyTowerEncode q' F' R' S' N' G' d' f0' a' W' sv D')
        (jetAct q' F' R' S' N' z' rem') :=
      (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' rem hq hF hR hG hrem_tr).eqSymm.eqTrans
        (hsweep.eqTrans (jet_add_congr q' F' N' (.eqRefl _) (jet_act_congr q' F' R' S' N' (.eqRefl z')
          (poly_towerDecodeRem_succ_step q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s').eqSymm)))
    have htail : Δ ⊢[PRAAx]
        jetAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') rem ≐
        jetAdd q' F' N'
          (polyTowerEncode q' F' R' S' N' G' d' f0' a' W'
            (polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') D' sv) D')
          (jetAct q' F' R' S' N' (coeffPower q' F' R' S' z' (succ s')) rem') := by
      refine (jet_act_congr q' F' R' S' N' (.eqRefl _) hrem_eq).eqTrans ?_
      refine (poly_act_add_poly q' F' R' S' N' _ _ _ pos).eqTrans ?_
      exact jet_add_congr q' F' N'
        (poly_towerEncode_act q' F' R' S' N' G' d' f0' a' W' _ sv D' D' hq hF hR hG haN (le_refl D')).eqSymm
        ((jet_act_pair q' F' R' S' N' (coeffPower q' F' R' S' z' s') z' rem' hq hF hR).eqTrans
          (jet_act_congr q' F' R' S' N' (coeff_power_succ q' F' R' S' z' s').eqSymm (.eqRefl rem')))
    have hacc_combine : Δ ⊢[PRAAx]
        jetAdd q' F' N' (polyTowerEncode q' F' R' S' N' G' d' f0' a' W' acc D')
          (polyTowerEncode q' F' R' S' N' G' d' f0' a' W'
            (polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' s') D' sv) D') ≐
        polyTowerEncode q' F' R' S' N' G' d' f0' a' W' acc' D' :=
      (poly_towerEncode_add q' F' R' S' N' G' d' f0' a' W' acc _ D' D' hq hF hR hG haN (le_refl D')).eqSymm.eqTrans
        (poly_towerEncode_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W')
          (poly_towerDecode_succ_step q' F' R' S' N' G' d' f0' a' z' U0' W' C' P' D' s').eqSymm
          (.eqRefl D'))
    refine ih.eqTrans ?_
    refine (jet_add_congr q' F' N' (.eqRefl _) htail).eqTrans ?_
    refine (jet_add_assoc q' F' N' _ _ _ pos).eqSymm.eqTrans ?_
    exact jet_add_congr q' F' N' hacc_combine (.eqRefl _)

/-- **Exact Right-Inverse Theorem (`Φ ∘ Ψ = id`)**:
For every polynomial `P` in `A = (R[T]/(T^N)) / (f0^D - z · U0)` with `z^k = 0`,
re-encoding the Nakayama decoded coordinate vector `Ψ(P)` reconstructs `P mod G`. -/
theorem poly_towerEncode_decode [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C P D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W
        (polyTowerDecode q F R S N G d f0 a z U0 W C P D k) D ≐
      polyMod q F R S N G d P := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prt_mul_le_self_left a D hD)
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prt_lt_of_two_mul_add_one d N (prt_le_two_mul_one_of_succ d a N hN)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hinv := poly_towerDecode_invariant q F R S N f0 a z U0 W C P D k
    hq hF hR hf0 ha hD hU0 hN hW hC hW_cong
  have htail0 : Γ ⊢[PRAAx] jetAct q F R S N (coeffPower q F R S z k)
      (polyTowerDecodeRem q F R S N G d f0 a z U0 W C P D k) ≐ jetZero q F N :=
    (jet_act_congr q F R S N hz (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _)
  have hEnc_red := poly_towerEncode_red q F R S N G d f0 a W
    (polyTowerDecode q F R S N G d f0 a z U0 W C P D k) D hq hF hR hG
  exact (hinv.eqTrans ((jet_add_congr q F N (.eqRefl _) htail0).eqTrans
    (poly_add_zero q F N _ pos hEnc_red))).eqSymm

private theorem prt_decode_zero_aux [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a z U0 W C D k j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haN : Γ ⊢[PRAAx] le a N)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx]
      entry (polyTowerDecode q F R S N G d f0 a z U0 W C (jetZero q F N) D k) j ≐
        jetZero q F N ⋏
      polyTowerDecodeRem q F R S N G d f0 a z U0 W C (jetZero q F N) D k ≐
        jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_entry, subst_polyTowerDecode, subst_polyTowerDecodeRem, subst_jetZero]
  · refine .andI ?_ ?_
    · exact (entry_congr (poly_towerDecode_zero_step q F R S N G d f0 a z U0 W C
        (jetZero q F N) D) (.eqRefl j)).eqTrans (poly_towerVecZero_at q F N D j hj)
    · exact (poly_towerDecodeRem_zero_step q F R S N G d f0 a z U0 W C
        (jetZero q F N) D).eqTrans (poly_mod_zero q F R S N G d hq hF hR hG)
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hf0, haN, hj] using
      [subst_entry, subst_polyTowerDecode, subst_polyTowerDecodeRem, subst_jetZero]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, D, j]
    let acc := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C'
      (jetZero q' F' N') D' k'
    let rem := polyTowerDecodeRem q' F' R' S' N' G' d' f0' a' z' U0' W' C'
      (jetZero q' F' N') D' k'
    have hsv0 := poly_towerSweepVec_zero q' F' R' S' N' G' d' f0' a' W' C' D' hq hF hR hG hf0 haN
    have hsr0 := poly_towerSweepRem_zero_poly q' F' R' S' N' G' d' f0' a' W' C' D' hq hF hR hG hf0 haN
    refine .andI ?_ ?_
    · let act := polyTowerVecAct q' F' R' S' N' (coeffPower q' F' R' S' z' k') D'
        (polyTowerSweepVec q' F' R' S' N' G' d' f0' a' W' C' rem D')
      have hstep : Δ ⊢[PRAAx] _ := entry_congr
        (poly_towerDecode_succ_step q' F' R' S' N' G' d' f0' a' z' U0' W' C'
          (jetZero q' F' N') D' k') (.eqRefl j')
      have ha1 := poly_towerVecAdd_at q' F' N' D' acc act j' hj
      have hact_e : Δ ⊢[PRAAx] entry act j' ≐ jetZero q' F' N' :=
        (poly_towerVecAct_at q' F' R' S' N' _ D' _ j' hj).eqTrans
          ((jet_act_congr q' F' R' S' N' (.eqRefl _)
            ((entry_congr (poly_towerSweepVec_congr q' F' R' S' N' G' d' f0' a' D'
              (.eqRefl W') (.eqRefl C') ih.andE₂) (.eqRefl j')).eqTrans
              (poly_towerVecZero_of_fm q' F' N' D' _ j' hsv0 hj))).eqTrans
            (poly_act_zero_poly q' F' R' S' N' _ pos))
      exact hstep.eqTrans (ha1.eqTrans ((jet_add_congr q' F' N' ih.andE₁ hact_e).eqTrans
        (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N'))))
    · exact (poly_towerDecodeRem_succ_step q' F' R' S' N' G' d' f0' a' z' U0' W' C'
        (jetZero q' F' N') D' k').eqTrans
        ((poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl U0')
          ((poly_towerSweepRem_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W') (.eqRefl C')
            ih.andE₂ (.eqRefl D')).eqTrans hsr0)).eqTrans
          (poly_modMul_zero_right q' F' R' S' N' G' d' U0' hq hF hR hG))

theorem poly_towerDecode_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a z U0 W C D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (jetZero q F N) D k) := by
  ipra_enter [hj] with [hq, hF, hR, hG, hf0, haN] using
    [subst_polyTowerVecZeroFm, subst_polyTowerDecode, subst_entry, subst_jetZero]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, z, U0, W, C, D, k]
  exact (prt_decode_zero_aux q' F' R' S' N' G' d' f0' a' z' U0' W' C' D' k' j
    hq hF hR hG hf0 haN hj).andE₁

end LeanProofs.IPRA.Algebra.FiniteSeries
