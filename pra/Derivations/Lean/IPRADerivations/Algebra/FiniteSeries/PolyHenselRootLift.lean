import IPRADerivations.Algebra.FiniteSeries.PolyComposition

/-!
# Constructive Hensel Root Lifting in `(R[T] / (T^N)) / (G)`

Constructive geometric unit lifting, finite Nakayama lemma, division-free joint
Newton–Schulz iteration, quadratic residual/inverse convergence, exact Hensel root
lifting and uniqueness, functoriality (`jetMap`, divisor projection, scalar
evaluation), and `$H$-adic` and `$p$-adic` specializations in `(R[T] / (T^N)) / (G)`
over `[Coefficients]`, `[ModularCoefficients]`, and `[UnitalCoefficients]`, with zero
`GRH` dependencies.

## Main Definitions & Theorems
- **Section 1 (Geometric Unit Lift & Nakayama)**: `polyModGeoData`, `polyModGeoSum`,
  `poly_modGeoSum_telescope`, `poly_modGeoSum_inv`, `poly_mod_nakayama_of_mul_sub`,
  `poly_mod_nakayama_zero`, `poly_mod_unit_lift`, `jet_map_polyModGeoSum`,
  `poly_modGeoSum_of_mul_factor`.
- **Section 2 (Joint Newton–Schulz Iteration)**: `polyNewtonNextRoot`, `polyNewtonNextInv`,
  `polyNewtonRoot`, `polyNewtonInv`, congruence/truncation lemmas, and single-step
  quadratic convergence `poly_newton_step_quadratic`.
- **Section 3 (Iterated Convergence, Lifting & Uniqueness)**: `polyNewtonWitA`,
  `polyNewtonWitB`, `polyNewtonWitC`, `polyNewtonWitZp`, `polyHenselInvFm`,
  `poly_hensel_newton_invariant`, `poly_hensel_exact_root`,
  `poly_hensel_root_unique_of_unit`, `poly_hensel_root_unique`.
- **Section 4 (Functoriality & Specializations)**: `jet_map_polyNewtonNextRoot`,
  `jet_map_polyNewtonNextInv`, `jet_map_polyNewtonRoot`, `jet_map_polyNewtonInv`,
  `poly_newtonNextRoot_of_mul_factor`, `poly_newtonNextInv_of_mul_factor`,
  `poly_newtonRoot_of_mul_factor`, `poly_newtonInv_of_mul_factor`,
  `poly_eval_hensel_root_of_root`, `poly_modPow_scale_unit`,
  `poly_modPow_power_self_zero`, `poly_hensel_lift_mod_power`,
  `poly_hensel_unique_mod_power`, `poly_padic_hensel_root`,
  `poly_padic_hensel_root_unique`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Private Helpers -/

omit [Coefficients] in
private theorem hrl_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem hrl_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (hrl_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

private theorem hrl_unit_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  jet_unit_one q F R S N hq hF hR

private theorem hrl_scale_two_of_red [ModularCoefficients]
    (q F N A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetScale q F N two A ≐ jetAdd q F N A A := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N two A pos)
    (poly_add_red q F N A A pos hA hA) ?_
  ipra_enter [hi] with [pos, hA] using [subst_jetScale, subst_jetAdd]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_at q' F' N' two A' i hi).eqTrans
    ((coeff_scale_two_of_red q' F' (entry A' i) pos (polyRed_at q' F' N' A' i hA hi)).eqTrans
      (jet_add_at q' F' N' A' A' i hi).eqSymm)

private theorem hrl_scale_mul [ModularCoefficients]
    (q F N a b A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetScale q F N b A) ≐ jetScale q F N (a * b) A := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N a _ pos)
    (poly_scale_red q F N (a * b) A pos) ?_
  ipra_enter [hi] with [pos] using [subst_jetScale]
  ipra_scope i sh Δ shifting [q, F, N, a, b, A]
  exact (jet_scale_at q' F' N' a' _ i hi).eqTrans
    ((scalar_right_congr q' F' a' (jet_scale_at q' F' N' b' A' i hi)).eqTrans
      ((scale_mul q' F' a' b' (entry A' i) pos).eqTrans
        (jet_scale_at q' F' N' (a' * b') A' i hi).eqSymm))

private theorem hrl_scale_dvd [ModularCoefficients]
    (q F N a A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hdvd : Γ ⊢[PRAAx] dvd q a) :
    Γ ⊢[PRAAx] jetScale q F N a A ≐ jetZero q F N := by
  have heq : Γ ⊢[PRAAx] a ≐ q * quo a q := eq_of_dvd' (Common.pos_of_one_le pos) hdvd
  refine (jet_scale_congr q F N heq (.eqRefl A)).eqTrans ?_
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N (q * quo a q) A pos)
    (poly_zero_red q F N) ?_
  ipra_enter [hi] with [pos] using [subst_jetScale, subst_jetZero, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, a, A]
  have hdvd' : Δ ⊢[PRAAx] dvd q' (q' * quo a' q') :=
    dvd_of_eq' (Common.pos_of_one_le pos) (.eqRefl (q' * quo a' q'))
  exact (jet_scale_at q' F' N' (q' * quo a' q') A' i hi).eqTrans
    ((ModularCoefficients.coeff_scale_dvd q' F' (q' * quo a' q') (entry A' i) pos hdvd').eqTrans
      (jet_zero_at q' F' N' i hi).eqSymm)

private theorem hrl_modMul_assoc_swap12 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polyModMul q F R S N G d B C) ≐
      polyModMul q F R S N G d B (polyModMul q F R S N G d A C) :=
  (poly_modMul_assoc q F R S N G d A B C hq hF hR hG h2d).eqSymm.eqTrans
    ((poly_modMul_congr q F R S N G d (poly_modMul_comm q F R S N G d A B hq hF) (.eqRefl C)).eqTrans
      (poly_modMul_assoc q F R S N G d B A C hq hF hR hG h2d))

private theorem hrl_modMul_pair_swap [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModMul q F R S N G d A B) (polyModMul q F R S N G d C D) ≐
      polyModMul q F R S N G d (polyModMul q F R S N G d A C) (polyModMul q F R S N G d B D) :=
  (poly_modMul_assoc q F R S N G d A B (polyModMul q F R S N G d C D) hq hF hR hG h2d).eqTrans
    ((poly_modMul_congr q F R S N G d (.eqRefl A)
        (hrl_modMul_assoc_swap12 q F R S N G d B C D hq hF hR hG h2d)).eqTrans
      (poly_modMul_assoc q F R S N G d A C (polyModMul q F R S N G d B D) hq hF hR hG h2d).eqSymm)

private theorem hrl_modMul_scale_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetScale q F N a A) B ≐
      jetScale q F N a (polyModMul q F R S N G d A B) :=
  (poly_modMul_congr q F R S N G d
      (poly_act_scale_unit q F R S N a A hq hF hR).eqSymm (.eqRefl B)).eqTrans
    ((poly_modMul_act_left q F R S N G d _ A B hq hF hR hG).eqTrans
      (poly_act_scale_unit q F R S N a (polyModMul q F R S N G d A B) hq hF hR))

private theorem hrl_modPow_two_eq_mul_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A two ≐ polyModMul q F R S N G d A A :=
  (poly_modPow_succ q F R S N G d A one).eqTrans
    ((poly_modMul_congr q F R S N G d (poly_modPow_one q F R S N G d A hq hF hR hG hd) (.eqRefl A)).eqTrans
      (poly_modMul_mod_left q F R S N G d A A hq hF hR hG))

private theorem hrl_modPow_zero_ge [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d Z t e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (ht : Γ ⊢[PRAAx] polyModPow q F R S N G d Z t ≐ jetZero q F N)
    (hte : Γ ⊢[PRAAx] le t e) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d Z e ≐ jetZero q F N :=
  (poly_modPow_congr q F R S N G d (.eqRefl Z) (hrl_add_monus t e hte).eqSymm).eqTrans
    ((poly_modPow_add q F R S N G d Z t (monus e t) hq hF hR hG hd h2d).eqTrans
      ((poly_modMul_congr q F R S N G d ht (.eqRefl _)).eqTrans
        (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)))

private theorem hrl_modPow_pw_two_succ [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d Z s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d
        (polyModPow q F R S N G d Z (pw two s)) (polyModPow q F R S N G d Z (pw two s)) ≐
      polyModPow q F R S N G d Z (pw two (succ s)) := by
  have htwo : Γ ⊢[PRAAx] pw two s + pw two s ≐ pw two (succ s) :=
    (by ipra_ring : Γ ⊢[PRAAx] pw two s + pw two s ≐ pw two s * two).eqTrans (pw_succ two s).eqSymm
  exact (poly_modPow_add q F R S N G d Z (pw two s) (pw two s) hq hF hR hG hd h2d).eqSymm.eqTrans
    (poly_modPow_congr q F R S N G d (.eqRefl Z) htwo)

private theorem hrl_eq_of_sub_zero [ModularCoefficients]
    (q F N A B : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hsub : Γ ⊢[PRAAx] polySub q F N A B ≐ jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ B :=
  (poly_sub_add_cancel q F N A B pos hA hB).eqSymm.eqTrans
    ((jet_add_congr q F N hsub (.eqRefl B)).eqTrans (poly_zero_add q F N B pos hB))

private theorem hrl_sub_sub_self [ModularCoefficients]
    (q F N A B : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polySub q F N A (polySub q F N A B) ≐ B :=
  (jet_add_congr q F N (.eqRefl A) (poly_neg_add q F N A (polyNeg q F N B) pos)).eqTrans
    ((jet_add_assoc q F N A (polyNeg q F N A) (polyNeg q F N (polyNeg q F N B)) pos).eqSymm.eqTrans
      ((jet_add_congr q F N (poly_add_neg q F N A pos hA) (poly_neg_neg q F N B pos hB)).eqTrans
        (poly_zero_add q F N B pos hB)))

private theorem hrl_add_sub_add_cancel_left [ModularCoefficients]
    (q F N A B C : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (_hC : Γ ⊢[PRAAx] jetScale q F N one C ≐ C) :
    Γ ⊢[PRAAx] polySub q F N (jetAdd q F N A B) (jetAdd q F N A C) ≐ polySub q F N B C :=
  (jet_add_congr q F N (.eqRefl (jetAdd q F N A B)) (poly_neg_add q F N A C pos)).eqTrans
    ((jet_add_assoc q F N (jetAdd q F N A B) (polyNeg q F N A) (polyNeg q F N C) pos).eqSymm.eqTrans
      (jet_add_congr q F N
        ((jet_add_assoc q F N A B (polyNeg q F N A) pos).eqTrans
          ((jet_add_congr q F N (.eqRefl A) (jet_add_comm q F N B (polyNeg q F N A))).eqTrans
            ((jet_add_assoc q F N A (polyNeg q F N A) B pos).eqSymm.eqTrans
              ((jet_add_congr q F N (poly_add_neg q F N A pos hA) (.eqRefl B)).eqTrans
                (poly_zero_add q F N B pos hB)))))
        (.eqRefl (polyNeg q F N C))))

/-! ## Section 1: Geometric Series Inverse, Unit Lift & Finite Nakayama -/

def polyModGeoData (q F R S N G d B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d B))
omit [Coefficients] in
ipra_subst polyModGeoData

private def polyModGeoStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyModGeoStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dB := sndT (sndT (var 2))
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dB
  let B := sndT dB
  polyMod q F R S N G d (jetAdd q F N (var 1) (polyModPow q F R S N G d B (var 0)))

/-- Constructive finite geometric sum `1 + B + ... + B^(t-1) (mod G, T^N)`. -/
def polyModGeoSum (q F R S N G d B t : PTm n) : PTm n :=
  ap2 (rec2 polyModGeoStart polyModGeoStep) t (polyModGeoData q F R S N G d B)
omit [Coefficients] in
ipra_subst polyModGeoSum [subst_ap2, subst_polyModGeoData]

theorem poly_modGeoSum_congr (q F R S N G d : PTm n) {B B' t t' : PTm n}
    (hB : Γ ⊢[PRAAx] B ≐ B') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d B t ≐ polyModGeoSum q F R S N G d B' t' := by
  ipra_congr (polyModGeoSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hB, ht]

theorem poly_modGeoSum_zero (q F R S N G d B : PTm n) :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d B zero ≐ jetZero q F N := by
  refine (rec2_zero polyModGeoStart polyModGeoStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyModGeoStart (polyModGeoData q F R S N G d B) ≐ _
  ipra_eval [inst1, polyModGeoStart, polyModGeoData, subst_jetZero]

theorem poly_modGeoSum_succ (q F R S N G d B k : PTm n) :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d B (succ k) ≐
      polyMod q F R S N G d
        (jetAdd q F N (polyModGeoSum q F R S N G d B k) (polyModPow q F R S N G d B k)) := by
  refine (rec2_succ polyModGeoStart polyModGeoStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyModGeoStep k (polyModGeoSum q F R S N G d B k)
    (polyModGeoData q F R S N G d B) ≐ _
  ipra_eval [polyModGeoStep, polyModGeoData, subst_polyMod, subst_jetAdd, subst_polyModPow]

theorem poly_modGeoSum_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModGeoSum q F R S N G d B t) d ≐
      polyModGeoSum q F R S N G d B t := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ t) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_modGeoSum_congr q F R S N G d (.eqRefl B) hz).eqTrans
        (poly_modGeoSum_zero q F R S N G d B)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_modGeoSum_congr q F R S N G d (.eqRefl B) hz).eqTrans
        (poly_modGeoSum_zero q F R S N G d B)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_modGeoSum_congr q F R S N G d (.eqRefl B) hs).eqTrans
        (poly_modGeoSum_succ q F R S N G d B (pred t))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_modGeoSum_congr q F R S N G d (.eqRefl B) hs).eqTrans
        (poly_modGeoSum_succ q F R S N G d B (pred t))).eqSymm

theorem poly_modGeoSum_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyModGeoSum q F R S N G d B t) ≐
      polyModGeoSum q F R S N G d B t :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_modGeoSum_trunc q F R S N G d B t hq hF hR hG)

theorem poly_modGeoSum_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d (polyMod q F R S N G d B) t ≐
      polyModGeoSum q F R S N G d B t := by
  ipra_induct t using [subst_polyModGeoSum, subst_polyMod]
  · exact (poly_modGeoSum_zero q F R S N G d _).eqTrans (poly_modGeoSum_zero q F R S N G d B).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG] using [subst_polyModGeoSum, subst_polyMod]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, B]
    exact (poly_modGeoSum_succ q' F' R' S' N' G' d' _ k).eqTrans
      ((poly_mod_congr q' F' R' S' N' G' d'
        (jet_add_congr q' F' N' ih (poly_modPow_mod_arg q' F' R' S' N' G' d' B' k hq hF hR hG))).eqTrans
        (poly_modGeoSum_succ q' F' R' S' N' G' d' B' k).eqSymm)

/-- Geometric telescoping identity `(1 - B) · ∑_{k<t} B^k ≡ 1 - B^t (mod G, T^N)`. -/
theorem poly_modGeoSum_telescope [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (_h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d
        (polySub q F N (jetUnit q F R S N) B) (polyModGeoSum q F R S N G d B t) ≐
      polySub q F N (jetUnit q F R S N) (polyModPow q F R S N G d B t) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct t using [subst_polyModMul, subst_polySub, subst_jetUnit, subst_polyModGeoSum, subst_polyModPow]
  · have hL : Γ ⊢[PRAAx] polyModMul q F R S N G d (polySub q F N (jetUnit q F R S N) B)
        (polyModGeoSum q F R S N G d B zero) ≐ jetZero q F N :=
      (poly_modMul_congr q F R S N G d (.eqRefl _) (poly_modGeoSum_zero q F R S N G d B)).eqTrans
        (poly_modMul_zero_right q F R S N G d _ hq hF hR hG)
    have hR' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) (polyModPow q F R S N G d B zero) ≐
        jetZero q F N :=
      (poly_sub_congr q F N (.eqRefl _) (poly_modPow_zero_of_one q F R S N G d B hq hF hR hG hd)).eqTrans
        (poly_sub_self q F N (jetUnit q F R S N) pos (hrl_unit_red q F R S N hq hF hR))
    exact hL.eqTrans hR'.eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, hB] using
      [subst_polyModMul, subst_polySub, subst_jetUnit, subst_polyModGeoSum, subst_polyModPow]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, B]
    let U := jetUnit q' F' R' S' N'
    let D := polySub q' F' N' U B'
    let Sk := polyModGeoSum q' F' R' S' N' G' d' B' k
    let Bk := polyModPow q' F' R' S' N' G' d' B' k
    let Bk1 := polyModPow q' F' R' S' N' G' d' B' (succ k)
    have hU_red := hrl_unit_red q' F' R' S' N' hq hF hR
    have hBk_red := poly_modPow_trunc q' F' R' S' N' G' d' B' k hq hF hR hG |>
      poly_red_of_trunc q' F' N' _ d' pos
    have hBk1_eq : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' B' Bk ≐ Bk1 :=
      (poly_modMul_comm q' F' R' S' N' G' d' B' Bk hq hF).eqTrans
        (poly_modPow_succ q' F' R' S' N' G' d' B' k).eqSymm
    have hBk1_red := poly_modPow_trunc q' F' R' S' N' G' d' B' (succ k) hq hF hR hG |>
      poly_red_of_trunc q' F' N' _ d' pos
    have hterm : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' D Bk ≐ polySub q' F' N' Bk Bk1 :=
      (poly_modMul_sub_left q' F' R' S' N' G' d' U B' Bk hq hF hR hG hB).eqTrans
        (poly_sub_congr q' F' N'
          ((poly_modMul_unit_left q' F' R' S' N' G' d' Bk hq hF hR hG hd).eqTrans
            (poly_modPow_mod q' F' R' S' N' G' d' B' k hq hF hR hG))
          hBk1_eq)
    have hadd : Δ ⊢[PRAAx] jetAdd q' F' N' (polySub q' F' N' U Bk) (polySub q' F' N' Bk Bk1) ≐
        polySub q' F' N' U Bk1 :=
      (jet_add_assoc q' F' N' (polySub q' F' N' U Bk) Bk (polyNeg q' F' N' Bk1) pos).eqSymm.eqTrans
        (jet_add_congr q' F' N' (poly_sub_add_cancel q' F' N' U Bk pos hU_red hBk_red)
          (.eqRefl (polyNeg q' F' N' Bk1)))
    refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl D)
      (poly_modGeoSum_succ q' F' R' S' N' G' d' B' k)).eqTrans ?_
    refine (poly_modMul_mod_right q' F' R' S' N' G' d' D (jetAdd q' F' N' Sk Bk) hq hF hR hG).eqTrans ?_
    refine (poly_modMul_add_right q' F' R' S' N' G' d' D Sk Bk hq hF hR hG).eqTrans ?_
    exact (jet_add_congr q' F' N' ih hterm).eqTrans hadd

/-- Geometric series inverse of `1 - B` modulo `(G, T^N)` whenever `B^t ≡ 0 (mod G, T^N)`. -/
theorem poly_modGeoSum_inv [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d B t ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d
        (polySub q F N (jetUnit q F R S N) B) (polyModGeoSum q F R S N G d B t) ≐
      jetUnit q F R S N :=
  have pos := le_trans Common.one_le_two hq
  (poly_modGeoSum_telescope q F R S N G d B t hq hF hR hG hd h2d hB).eqTrans
    ((poly_sub_congr q F N (.eqRefl _) hBt).eqTrans
      (poly_sub_zero q F N (jetUnit q F R S N) pos (hrl_unit_red q F R S N hq hF hR)))

/-- Finite Nakayama lemma in `(R[T]/(T^N))/(G)`: if `A · (1 - B) ≡ 0` and `B^t ≡ 0`, then `A ≡ 0`. -/
theorem poly_mod_nakayama_of_mul_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d B t ≐ jetZero q F N)
    (hzero : Γ ⊢[PRAAx] polyModMul q F R S N G d A (polySub q F N (jetUnit q F R S N) B) ≐
      jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ jetZero q F N := by
  let Ssum := polyModGeoSum q F R S N G d B t
  let D := polySub q F N (jetUnit q F R S N) B
  have hinv := poly_modGeoSum_inv q F R S N G d B t hq hF hR hG hd h2d hB hBt
  refine (poly_mod_eq_self_of_trunc q F R S N G d A hq hF hR hG hA).eqSymm.eqTrans ?_
  refine (poly_modMul_unit_right q F R S N G d A hq hF hR hG hd).eqSymm.eqTrans ?_
  refine (poly_modMul_congr q F R S N G d (.eqRefl A) hinv.eqSymm).eqTrans ?_
  refine (poly_modMul_assoc q F R S N G d A D Ssum hq hF hR hG h2d).eqSymm.eqTrans ?_
  exact (poly_modMul_congr q F R S N G d hzero (.eqRefl Ssum)).eqTrans
    (poly_modMul_zero_left q F R S N G d Ssum hq hF hR hG)

/-- Finite Nakayama lemma: if `A · B ≡ A` and `B^t ≡ 0 (mod G, T^N)`, then `A ≡ 0`. -/
theorem poly_mod_nakayama_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d B t ≐ jetZero q F N)
    (hfix : Γ ⊢[PRAAx] polyModMul q F R S N G d A B ≐ A) :
    Γ ⊢[PRAAx] A ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hA_red := poly_red_of_trunc q F N A d pos hA
  have hzero : Γ ⊢[PRAAx] polyModMul q F R S N G d A (polySub q F N (jetUnit q F R S N) B) ≐
      jetZero q F N :=
    (poly_modMul_sub_right q F R S N G d A (jetUnit q F R S N) B hq hF hR hG hB).eqTrans
      ((poly_sub_congr q F N
        ((poly_modMul_unit_right q F R S N G d A hq hF hR hG hd).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d A hq hF hR hG hA))
        hfix).eqTrans (poly_sub_self q F N A pos hA_red))
  exact poly_mod_nakayama_of_mul_sub q F R S N G d A B t hq hF hR hG hd h2d hA hB hBt hzero

/-- Exact unit lifting in `(R[T]/(T^N))/(G)` when `B = 1 - X · U` satisfies `B^t ≡ 0`. -/
theorem poly_mod_unit_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d X U t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d
      (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U)) t ≐ jetZero q F N) :
    let B := polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U)
    Γ ⊢[PRAAx] polyModMul q F R S N G d X
        (polyModMul q F R S N G d U (polyModGeoSum q F R S N G d B t)) ≐
      jetUnit q F R S N := by
  intro B
  have pos := le_trans Common.one_le_two hq
  have hXU_red := poly_modMul_red q F R S N G d X U hq hF hR hG
  have hB_red : Γ ⊢[PRAAx] jetScale q F N one B ≐ B :=
    poly_sub_red q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U) pos
      (hrl_unit_red q F R S N hq hF hR)
  have h1B : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) B ≐ polyModMul q F R S N G d X U :=
    hrl_sub_sub_self q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U) pos
      (hrl_unit_red q F R S N hq hF hR) hXU_red
  refine (poly_modMul_assoc q F R S N G d X U (polyModGeoSum q F R S N G d B t) hq hF hR hG h2d).eqSymm.eqTrans ?_
  refine (poly_modMul_congr q F R S N G d h1B.eqSymm (.eqRefl _)).eqTrans ?_
  exact poly_modGeoSum_inv q F R S N G d B t hq hF hR hG hd h2d hB_red hBt

theorem jet_map_polyModGeoSum [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d B t : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModGeoSum q₁ F₁ R₁ S₁ N G d B t) ≐
      polyModGeoSum q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x B) t := by
  ipra_induct t using [subst_jetMap, subst_polyModGeoSum]
  · exact (jet_map_congr φ N x (poly_modGeoSum_zero q₁ F₁ R₁ S₁ N G d B)).eqTrans
      ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
        (poly_modGeoSum_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x B)).eqSymm)
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
      [subst_jetMap, subst_polyModGeoSum]
    ipra_scope k sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, B]
    refine (jet_map_congr φ N' x' (poly_modGeoSum_succ q₁' F₁' R₁' S₁' N' G' d' B' k)).eqTrans ?_
    refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
        (jet_add_congr q₂' F₂' N' ih
          (jet_map_polyModPow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' B' k
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)))).eqTrans ?_
    exact (poly_modGeoSum_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      (jetMap φ N' x' B') k).eqSymm

theorem poly_modGeoSum_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyModGeoSum q F R S N Pmod dP B t) ≐
      polyModGeoSum q F R S N G dG B t := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct t using [subst_polyMod, subst_polyModGeoSum]
  · exact (poly_mod_congr q F R S N G dG (poly_modGeoSum_zero q F R S N Pmod dP B)).eqTrans
      ((poly_mod_zero q F R S N G dG hq hF hR hG).eqTrans
        (poly_modGeoSum_zero q F R S N G dG B).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hP, hG, hH, hdeg, hfac, h2P] using
      [subst_polyMod, subst_polyModGeoSum]
    ipra_scope k sh Δ shifting [q, F, R, S, N, Pmod, G, H, dP, dG, dH, B]
    refine (poly_mod_congr q' F' R' S' N' G' dG'
      (poly_modGeoSum_succ q' F' R' S' N' Pmod' dP' B' k)).eqTrans ?_
    refine (poly_mod_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' _
      hq hF hR hP hG hH hdeg hfac).eqTrans ?_
    refine (poly_mod_add q' F' R' S' N' G' dG' _ _ hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q' F' N' ih
      (poly_modPow_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' B' k
        hq hF hR hP hG hH hdeg hfac h2P)).eqTrans ?_
    refine (poly_mod_eq_self_of_trunc q' F' R' S' N' G' dG' _ hq hF hR hG
      (poly_trunc_add q' F' N' _ _ dG' pos
        (poly_modGeoSum_trunc q' F' R' S' N' G' dG' B' k hq hF hR hG)
        (poly_modPow_trunc q' F' R' S' N' G' dG' B' k hq hF hR hG))).eqSymm.eqTrans ?_
    exact (poly_modGeoSum_succ q' F' R' S' N' G' dG' B' k).eqSymm

/-! ## Section 2: Joint Newton–Schulz Iteration in `(R[T] / (T^N)) / (G)` -/

/-- One division-free Newton root update `w' = w - u · P(w) mod (G, T^N)`. -/
def polyNewtonNextRoot (q F R S N G d P m w u : PTm n) : PTm n :=
  polyMod q F R S N G d
    (polySub q F N w (polyModMul q F R S N G d u (polyCompMod q F R S N G d P w m)))
omit [Coefficients] in
ipra_subst polyNewtonNextRoot [subst_polyMod, subst_polySub, subst_polyModMul, subst_polyCompMod]

/-- One Schultz inverse update `u' = u · (2 - P'(w') · u) mod (G, T^N)`. -/
def polyNewtonNextInv (q F R S N G d P m w u : PTm n) : PTm n :=
  let w' := polyNewtonNextRoot q F R S N G d P m w u
  polyModMul q F R S N G d u
    (polySub q F N (jetScale q F N two (jetUnit q F R S N))
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) w' (monus m one)) u))
omit [Coefficients] in
ipra_subst polyNewtonNextInv
  [subst_polyModMul, subst_polySub, subst_jetScale, subst_jetUnit, subst_polyCompMod,
   subst_polyDeriv, subst_polyNewtonNextRoot]

private def polyNewtonStart : PTm 1 := sndT (var 0)

private def polyNewtonData (q F R S N G d P m : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT P m)))
omit [Coefficients] in
ipra_subst polyNewtonData

private def polyNewtonParam (q F R S N G d P m w0 u0 : PTm n) : PTm n :=
  pairT (polyNewtonData q F R S N G d P m) (pairT w0 u0)
omit [Coefficients] in
ipra_subst polyNewtonParam [subst_polyNewtonData]

private def polyNewtonStep : PTm 3 :=
  let nd := fstT (var 2)
  let qF := fstT (fstT nd)
  let rs := sndT (fstT nd)
  let nG := fstT (sndT nd)
  let dPm := sndT (sndT nd)
  let Pm := sndT dPm
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dPm
  let P := fstT Pm
  let m := sndT Pm
  let w := fstT (var 1)
  let u := sndT (var 1)
  pairT (polyNewtonNextRoot q F R S N G d P m w u)
    (polyNewtonNextInv q F R S N G d P m w u)

private def polyNewtonPair (q F R S N G d P m w0 u0 s : PTm n) : PTm n :=
  ap2 (rec2 polyNewtonStart polyNewtonStep) s (polyNewtonParam q F R S N G d P m w0 u0)
omit [Coefficients] in
ipra_subst polyNewtonPair [subst_ap2, subst_polyNewtonParam]

/-- Joint Newton–Schulz root iterate `w_s` in `(R[T]/(T^N))/(G)`. -/
def polyNewtonRoot (q F R S N G d P m w0 u0 s : PTm n) : PTm n :=
  fstT (polyNewtonPair q F R S N G d P m w0 u0 s)
omit [Coefficients] in
ipra_subst polyNewtonRoot [subst_polyNewtonPair]

/-- Joint Newton–Schulz inverse iterate `u_s` in `(R[T]/(T^N))/(G)`. -/
def polyNewtonInv (q F R S N G d P m w0 u0 s : PTm n) : PTm n :=
  sndT (polyNewtonPair q F R S N G d P m w0 u0 s)
omit [Coefficients] in
ipra_subst polyNewtonInv [subst_polyNewtonPair]

private theorem poly_newtonPair_zero (q F R S N G d P m w0 u0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonPair q F R S N G d P m w0 u0 zero ≐ pairT w0 u0 := by
  refine (rec2_zero polyNewtonStart polyNewtonStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyNewtonStart (polyNewtonParam q F R S N G d P m w0 u0) ≐ _
  ipra_eval [inst1, polyNewtonStart, polyNewtonParam]

private theorem poly_newtonPair_succ (q F R S N G d P m w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] polyNewtonPair q F R S N G d P m w0 u0 (succ s) ≐
      pairT
        (polyNewtonNextRoot q F R S N G d P m
          (polyNewtonRoot q F R S N G d P m w0 u0 s) (polyNewtonInv q F R S N G d P m w0 u0 s))
        (polyNewtonNextInv q F R S N G d P m
          (polyNewtonRoot q F R S N G d P m w0 u0 s) (polyNewtonInv q F R S N G d P m w0 u0 s)) := by
  refine (rec2_succ polyNewtonStart polyNewtonStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyNewtonStep s (polyNewtonPair q F R S N G d P m w0 u0 s)
    (polyNewtonParam q F R S N G d P m w0 u0) ≐ _
  ipra_eval [polyNewtonStep, polyNewtonParam, polyNewtonData,
    subst_polyNewtonNextRoot, subst_polyNewtonNextInv]

theorem poly_newtonNextRoot_congr (q F R S N G d P m : PTm n) {w w' u u' : PTm n}
    (hw : Γ ⊢[PRAAx] w ≐ w') (hu : Γ ⊢[PRAAx] u ≐ u') :
    Γ ⊢[PRAAx] polyNewtonNextRoot q F R S N G d P m w u ≐
      polyNewtonNextRoot q F R S N G d P m w' u' := by
  ipra_congr (polyNewtonNextRoot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
      .eqRefl P, .eqRefl m, hw, hu]

theorem poly_newtonNextInv_congr (q F R S N G d P m : PTm n) {w w' u u' : PTm n}
    (hw : Γ ⊢[PRAAx] w ≐ w') (hu : Γ ⊢[PRAAx] u ≐ u') :
    Γ ⊢[PRAAx] polyNewtonNextInv q F R S N G d P m w u ≐
      polyNewtonNextInv q F R S N G d P m w' u' := by
  ipra_congr (polyNewtonNextInv (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
      .eqRefl P, .eqRefl m, hw, hu]

theorem poly_newtonNextRoot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyNewtonNextRoot q F R S N G d P m w u) d ≐
      polyNewtonNextRoot q F R S N G d P m w u :=
  poly_mod_trunc q F R S N G d _ hq hF hR hG

theorem poly_newtonNextInv_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyNewtonNextInv q F R S N G d P m w u) d ≐
      polyNewtonNextInv q F R S N G d P m w u :=
  poly_modMul_trunc q F R S N G d _ _ hq hF hR hG

theorem poly_newtonRoot_congr (q F R S N G d P m : PTm n) {w0 w0' u0 u0' s s' : PTm n}
    (hw0 : Γ ⊢[PRAAx] w0 ≐ w0') (hu0 : Γ ⊢[PRAAx] u0 ≐ u0') (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] polyNewtonRoot q F R S N G d P m w0 u0 s ≐
      polyNewtonRoot q F R S N G d P m w0' u0' s' := by
  ipra_congr (polyNewtonRoot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
      .eqRefl P, .eqRefl m, hw0, hu0, hs]

theorem poly_newtonInv_congr (q F R S N G d P m : PTm n) {w0 w0' u0 u0' s s' : PTm n}
    (hw0 : Γ ⊢[PRAAx] w0 ≐ w0') (hu0 : Γ ⊢[PRAAx] u0 ≐ u0') (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] polyNewtonInv q F R S N G d P m w0 u0 s ≐
      polyNewtonInv q F R S N G d P m w0' u0' s' := by
  ipra_congr (polyNewtonInv (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
      .eqRefl P, .eqRefl m, hw0, hu0, hs]

theorem poly_newtonRoot_zero (q F R S N G d P m w0 u0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonRoot q F R S N G d P m w0 u0 zero ≐ w0 :=
  (congrFst (poly_newtonPair_zero q F R S N G d P m w0 u0)).eqTrans (fst_pair _ _)

theorem poly_newtonInv_zero (q F R S N G d P m w0 u0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonInv q F R S N G d P m w0 u0 zero ≐ u0 :=
  (congrSnd (poly_newtonPair_zero q F R S N G d P m w0 u0)).eqTrans (snd_pair _ _)

theorem poly_newtonRoot_succ (q F R S N G d P m w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] polyNewtonRoot q F R S N G d P m w0 u0 (succ s) ≐
      polyNewtonNextRoot q F R S N G d P m
        (polyNewtonRoot q F R S N G d P m w0 u0 s) (polyNewtonInv q F R S N G d P m w0 u0 s) :=
  (congrFst (poly_newtonPair_succ q F R S N G d P m w0 u0 s)).eqTrans (fst_pair _ _)

theorem poly_newtonInv_succ (q F R S N G d P m w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] polyNewtonInv q F R S N G d P m w0 u0 (succ s) ≐
      polyNewtonNextInv q F R S N G d P m
        (polyNewtonRoot q F R S N G d P m w0 u0 s) (polyNewtonInv q F R S N G d P m w0 u0 s) :=
  (congrSnd (poly_newtonPair_succ q F R S N G d P m w0 u0 s)).eqTrans (snd_pair _ _)

theorem poly_newtonRoot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hw0 : Γ ⊢[PRAAx] polyTrunc q F N w0 d ≐ w0) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyNewtonRoot q F R S N G d P m w0 u0 s) d ≐
      polyNewtonRoot q F R S N G d P m w0 u0 s := by
  ipra_cases (zero_or_succ s) as [hz, hs] with [hq, hF, hR, hG, hw0]
  · refine (poly_trunc_congr q F N
      ((poly_newtonRoot_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hz).eqTrans
        (poly_newtonRoot_zero q F R S N G d P m w0 u0)) (.eqRefl d)).eqTrans ?_
    exact hw0.eqTrans
      ((poly_newtonRoot_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hz).eqTrans
        (poly_newtonRoot_zero q F R S N G d P m w0 u0)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_newtonRoot_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hs).eqTrans
        (poly_newtonRoot_succ q F R S N G d P m w0 u0 (pred s))) (.eqRefl d)).eqTrans ?_
    exact (poly_newtonNextRoot_trunc q F R S N G d P m _ _ hq hF hR hG).eqTrans
      ((poly_newtonRoot_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hs).eqTrans
        (poly_newtonRoot_succ q F R S N G d P m w0 u0 (pred s))).eqSymm

theorem poly_newtonInv_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 d ≐ u0) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyNewtonInv q F R S N G d P m w0 u0 s) d ≐
      polyNewtonInv q F R S N G d P m w0 u0 s := by
  ipra_cases (zero_or_succ s) as [hz, hs] with [hq, hF, hR, hG, hu0]
  · refine (poly_trunc_congr q F N
      ((poly_newtonInv_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hz).eqTrans
        (poly_newtonInv_zero q F R S N G d P m w0 u0)) (.eqRefl d)).eqTrans ?_
    exact hu0.eqTrans
      ((poly_newtonInv_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hz).eqTrans
        (poly_newtonInv_zero q F R S N G d P m w0 u0)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_newtonInv_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hs).eqTrans
        (poly_newtonInv_succ q F R S N G d P m w0 u0 (pred s))) (.eqRefl d)).eqTrans ?_
    exact (poly_newtonNextInv_trunc q F R S N G d P m _ _ hq hF hR hG).eqTrans
      ((poly_newtonInv_congr q F R S N G d P m (.eqRefl w0) (.eqRefl u0) hs).eqTrans
        (poly_newtonInv_succ q F R S N G d P m w0 u0 (pred s))).eqSymm

/-- Exact single-step quadratic contraction of residual and inverse defect in `(R[T]/(T^N))/(G)`. -/
theorem poly_newton_step_quadratic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w u z a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hw : Γ ⊢[PRAAx] polyTrunc q F N w d ≐ w)
    (hf : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w m ≐ polyModMul q F R S N G d z a)
    (hinv : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) w (monus m one)) u) ≐
      polyModMul q F R S N G d z b) :
    let w' := polyNewtonNextRoot q F R S N G d P m w u
    let u' := polyNewtonNextInv q F R S N G d P m w u
    let mul := polyModMul q F R S N G d
    let fw := polyCompMod q F R S N G d P w m
    let h := polyNeg q F N (mul u fw)
    let Q := polyCompModTaylorQuot q F R S N G d P w h m
    let D := polyCompModFirstQuot q F R S N G d (polyDeriv q F N P) w h (monus m one)
    let e := jetAdd q F N b (mul (mul u a) (mul D u))
    Γ ⊢[PRAAx] polyTrunc q F N w' d ≐ w' ⋏
      polyTrunc q F N u' d ≐ u' ⋏
      w' ≐ jetAdd q F N w (mul z (polyNeg q F N (mul u a))) ⋏
      polyCompMod q F R S N G d P w' m ≐
        mul (mul z z) (jetAdd q F N (mul b a) (mul (mul (mul u a) (mul u a)) Q)) ⋏
      polySub q F N (jetUnit q F R S N)
        (mul (polyCompMod q F R S N G d (polyDeriv q F N P) w' (monus m one)) u') ≐
        mul (mul z z) (mul e e) := by
  intro w' u' mul fw h Q D e
  have pos := le_trans Common.one_le_two hq
  let unit := jetUnit q F R S N
  let df := polyCompMod q F R S N G d (polyDeriv q F N P) w (monus m one)
  have hunit_red := hrl_unit_red q F R S N hq hF hR
  have hufw_tr := poly_modMul_trunc q F R S N G d u fw hq hF hR hG
  have hufw_red := poly_red_of_trunc q F N (mul u fw) d pos hufw_tr
  have hh_tr := poly_trunc_neg q F N (mul u fw) d pos hufw_tr
  have hw'_tr : Γ ⊢[PRAAx] polyTrunc q F N w' d ≐ w' :=
    poly_newtonNextRoot_trunc q F R S N G d P m w u hq hF hR hG
  have hu'_tr : Γ ⊢[PRAAx] polyTrunc q F N u' d ≐ u' :=
    poly_newtonNextInv_trunc q F R S N G d P m w u hq hF hR hG
  have hw'_eq_wh : Γ ⊢[PRAAx] w' ≐ jetAdd q F N w h :=
    poly_mod_eq_self_of_trunc q F R S N G d (jetAdd q F N w h) hq hF hR hG
      (poly_trunc_add q F N w h d pos hw hh_tr)
  have hufw_eq : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
    (poly_modMul_congr q F R S N G d (.eqRefl u) hf).eqTrans
      (hrl_modMul_assoc_swap12 q F R S N G d u z a hq hF hR hG h2d)
  have hh_eq : Γ ⊢[PRAAx] h ≐ mul z (polyNeg q F N (mul u a)) :=
    (poly_neg_congr q F N hufw_eq).eqTrans
      (poly_modMul_neg_right q F R S N G d z (mul u a) hq hF hR hG
        (poly_modMul_red q F R S N G d u a hq hF hR hG)).eqSymm
  have hw'_step : Γ ⊢[PRAAx] w' ≐ jetAdd q F N w (mul z (polyNeg q F N (mul u a))) :=
    hw'_eq_wh.eqTrans (jet_add_congr q F N (.eqRefl w) hh_eq)
  have hh_sq : Γ ⊢[PRAAx] polyModPow q F R S N G d h two ≐ mul (mul z z) (mul (mul u a) (mul u a)) := by
    have hneg_sq : Γ ⊢[PRAAx] mul h h ≐ mul (mul u fw) (mul u fw) :=
      (poly_modMul_neg_left q F R S N G d (mul u fw) h hq hF hR hG hufw_red).eqTrans
        ((poly_neg_congr q F N
          (poly_modMul_neg_right q F R S N G d (mul u fw) (mul u fw) hq hF hR hG hufw_red)).eqTrans
          (poly_neg_neg q F N (mul (mul u fw) (mul u fw)) pos
            (poly_modMul_red q F R S N G d (mul u fw) (mul u fw) hq hF hR hG)))
    exact (hrl_modPow_two_eq_mul_self q F R S N G d h hq hF hR hG hd).eqTrans
      (hneg_sq.eqTrans
        ((poly_modMul_congr q F R S N G d hufw_eq hufw_eq).eqTrans
          (hrl_modMul_pair_swap q F R S N G d z (mul u a) z (mul u a) hq hF hR hG h2d)))
  have hEvalW' : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w' m ≐
      mul (mul z z) (jetAdd q F N (mul b a) (mul (mul (mul u a) (mul u a)) Q)) := by
    have hTay := poly_compMod_taylor q F R S N G d P w h m hq hF hR hG h2d hmN
    have hlin : Γ ⊢[PRAAx] jetAdd q F N fw (mul df h) ≐ mul (mul z z) (mul b a) := by
      have hfw_unit : Γ ⊢[PRAAx] fw ≐ mul unit fw :=
        (poly_compMod_mod_self q F R S N G d P w m hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_unit_left q F R S N G d fw hq hF hR hG hd).eqSymm
      have hdf_neg : Γ ⊢[PRAAx] mul df h ≐ polyNeg q F N (mul (mul df u) fw) :=
        (poly_modMul_neg_right q F R S N G d df (mul u fw) hq hF hR hG hufw_red).eqTrans
          (poly_neg_congr q F N (poly_modMul_assoc q F R S N G d df u fw hq hF hR hG h2d).eqSymm)
      have hsub : Γ ⊢[PRAAx] jetAdd q F N fw (mul df h) ≐ mul (polySub q F N unit (mul df u)) fw :=
        (jet_add_congr q F N hfw_unit hdf_neg).eqTrans
          (poly_modMul_sub_left q F R S N G d unit (mul df u) fw hq hF hR hG
            (poly_modMul_red q F R S N G d df u hq hF hR hG)).eqSymm
      exact hsub.eqTrans
        ((poly_modMul_congr q F R S N G d hinv hf).eqTrans
          (hrl_modMul_pair_swap q F R S N G d z b z a hq hF hR hG h2d))
    have hquad : Γ ⊢[PRAAx] mul (polyModPow q F R S N G d h two) Q ≐
        mul (mul z z) (mul (mul (mul u a) (mul u a)) Q) :=
      (poly_modMul_congr q F R S N G d hh_sq (.eqRefl Q)).eqTrans
        (poly_modMul_assoc q F R S N G d (mul z z) (mul (mul u a) (mul u a)) Q hq hF hR hG h2d)
    have hsum_mod := (poly_modMul_add_right q F R S N G d (mul z z) (mul b a)
      (mul (mul (mul u a) (mul u a)) Q) hq hF hR hG).eqSymm
    refine (poly_compMod_congr q F R S N G d (.eqRefl P) hw'_eq_wh (.eqRefl m)).eqTrans ?_
    refine hTay.eqTrans ?_
    refine (poly_mod_congr q F R S N G d
      ((jet_add_congr q F N (.eqRefl fw) (jet_add_congr q F N (.eqRefl (mul df h)) hquad)).eqTrans
        ((jet_add_assoc q F N fw (mul df h) (mul (mul z z) (mul (mul (mul u a) (mul u a)) Q)) pos).eqSymm.eqTrans
          ((jet_add_congr q F N hlin (.eqRefl _)).eqTrans hsum_mod)))).eqTrans ?_
    exact poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
      (poly_modMul_trunc q F R S N G d _ _ hq hF hR hG)
  have hInvW' : Γ ⊢[PRAAx] polySub q F N unit
      (mul (polyCompMod q F R S N G d (polyDeriv q F N P) w' (monus m one)) u') ≐
      mul (mul z z) (mul e e) := by
    let df' := polyCompMod q F R S N G d (polyDeriv q F N P) w' (monus m one)
    let x := mul df' u
    let r' := polySub q F N unit x
    have hdf_tr := poly_compMod_trunc q F R S N G d (polyDeriv q F N P) w (monus m one) hq hF hR hG
    have hx_red := poly_modMul_red q F R S N G d df' u hq hF hR hG
    have hD_tr := poly_compMod_firstQuot_trunc q F R S N G d (polyDeriv q F N P) w h (monus m one)
      hq hF hR hG
    have hhD_tr := poly_modMul_trunc q F R S N G d h D hq hF hR hG
    have hDerivExp : Γ ⊢[PRAAx] df' ≐ jetAdd q F N df (mul h D) :=
      (poly_compMod_congr q F R S N G d (.eqRefl _) hw'_eq_wh (.eqRefl _)).eqTrans
        ((poly_compMod_add_first q F R S N G d (polyDeriv q F N P) w h (monus m one) hq hF hR hG h2d).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d (jetAdd q F N df (mul h D)) hq hF hR hG
            (poly_trunc_add q F N df (mul h D) d pos hdf_tr hhD_tr)))
    have hxExp : Γ ⊢[PRAAx] x ≐ jetAdd q F N (mul df u) (mul h (mul D u)) :=
      (poly_modMul_congr q F R S N G d hDerivExp (.eqRefl u)).eqTrans
        ((poly_modMul_add_left q F R S N G d df (mul h D) u hq hF hR hG).eqTrans
          (jet_add_congr q F N (.eqRefl (mul df u))
            (poly_modMul_assoc q F R S N G d h D u hq hF hR hG h2d)))
    have hNegTerm : Γ ⊢[PRAAx] polyNeg q F N (mul h (mul D u)) ≐ mul z (mul (mul u a) (mul D u)) :=
      (poly_neg_congr q F N
        (poly_modMul_neg_left q F R S N G d (mul u fw) (mul D u) hq hF hR hG hufw_red)).eqTrans
        ((poly_neg_neg q F N (mul (mul u fw) (mul D u)) pos
          (poly_modMul_red q F R S N G d (mul u fw) (mul D u) hq hF hR hG)).eqTrans
          ((poly_modMul_congr q F R S N G d hufw_eq (.eqRefl (mul D u))).eqTrans
            (poly_modMul_assoc q F R S N G d z (mul u a) (mul D u) hq hF hR hG h2d)))
    have hr'_eq : Γ ⊢[PRAAx] r' ≐ mul z e :=
      (poly_sub_congr q F N (.eqRefl unit) hxExp).eqTrans
        ((jet_add_congr q F N (.eqRefl unit)
          (poly_neg_add q F N (mul df u) (mul h (mul D u)) pos)).eqTrans
          ((jet_add_assoc q F N unit (polyNeg q F N (mul df u))
            (polyNeg q F N (mul h (mul D u))) pos).eqSymm.eqTrans
            ((jet_add_congr q F N hinv hNegTerm).eqTrans
              (poly_modMul_add_right q F R S N G d z b (mul (mul u a) (mul D u)) hq hF hR hG).eqSymm)))
    have htwoSub : Γ ⊢[PRAAx] polySub q F N (jetScale q F N two unit) x ≐ jetAdd q F N unit r' :=
      (jet_add_congr q F N (hrl_scale_two_of_red q F N unit pos hunit_red) (.eqRefl (polyNeg q F N x))).eqTrans
        (jet_add_assoc q F N unit unit (polyNeg q F N x) pos)
    have hx_add_r : Γ ⊢[PRAAx] jetAdd q F N x r' ≐ unit :=
      (jet_add_comm q F N x r').eqTrans (poly_sub_add_cancel q F N unit x pos hunit_red hx_red)
    have hProdId : Γ ⊢[PRAAx] jetAdd q F N (mul df' u') (mul r' r') ≐ unit := by
      have hu'Eq : Γ ⊢[PRAAx] mul df' u' ≐ mul x (jetAdd q F N unit r') :=
        (poly_modMul_assoc q F R S N G d df' u _ hq hF hR hG h2d).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d (.eqRefl x) htwoSub)
      have hMulSum : Γ ⊢[PRAAx] mul x (jetAdd q F N unit r') ≐ jetAdd q F N x (mul x r') :=
        (poly_modMul_add_right q F R S N G d x unit r' hq hF hR hG).eqTrans
          (jet_add_congr q F N
            ((poly_modMul_unit_right q F R S N G d x hq hF hR hG hd).eqTrans
              (poly_mod_eq_self_of_trunc q F R S N G d x hq hF hR hG
                (poly_modMul_trunc q F R S N G d df' u hq hF hR hG)))
            (.eqRefl (mul x r')))
      refine (jet_add_congr q F N (hu'Eq.eqTrans hMulSum) (.eqRefl (mul r' r'))).eqTrans ?_
      refine (jet_add_assoc q F N x (mul x r') (mul r' r') pos).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl x) ?_).eqTrans hx_add_r
      exact (poly_modMul_add_left q F R S N G d x r' r' hq hF hR hG).eqSymm.eqTrans
        ((poly_modMul_congr q F R S N G d hx_add_r (.eqRefl r')).eqTrans
          ((poly_modMul_unit_left q F R S N G d r' hq hF hR hG hd).eqTrans
            (poly_mod_eq_self_of_trunc q F R S N G d r' hq hF hR hG
              (poly_trunc_sub q F N unit x d pos (poly_trunc_unit q F R S N d hq hF hR hd)
                (poly_modMul_trunc q F R S N G d df' u hq hF hR hG)))))
    have hSubEq : Γ ⊢[PRAAx] polySub q F N unit (mul df' u') ≐ mul r' r' :=
      (poly_sub_congr q F N hProdId.eqSymm (.eqRefl (mul df' u'))).eqTrans
        ((jet_add_congr q F N (jet_add_comm q F N (mul df' u') (mul r' r'))
          (.eqRefl (polyNeg q F N (mul df' u')))).eqTrans
          (poly_add_sub_cancel q F N (mul r' r') (mul df' u') pos
            (poly_modMul_red q F R S N G d r' r' hq hF hR hG)
            (poly_modMul_red q F R S N G d df' u' hq hF hR hG)))
    exact hSubEq.eqTrans
      ((poly_modMul_congr q F R S N G d hr'_eq hr'_eq).eqTrans
        (hrl_modMul_pair_swap q F R S N G d z e z e hq hF hR hG h2d))
  exact .andI hw'_tr (.andI hu'_tr (.andI hw'_step (.andI hEvalW' hInvW')))

/-! ## Section 3: Iterated Convergence, Exact Hensel Root Lifting & Uniqueness -/

private def polyNewtonCertStart : PTm 1 := sndT (var 0)

private def polyNewtonCertData (q F R S N G d P m z w0 u0 a0 b0 : PTm n) : PTm n :=
  pairT (pairT (polyNewtonData q F R S N G d P m) (pairT z (pairT w0 u0)))
    (pairT a0 (pairT b0 (pairT (jetZero q F N) (jetUnit q F R S N))))
omit [Coefficients] in
ipra_subst polyNewtonCertData [subst_polyNewtonData, subst_jetZero, subst_jetUnit]

private def polyNewtonCertStep : PTm 3 :=
  let params := fstT (var 2)
  let nd := fstT params
  let zwu := sndT params
  let z := fstT zwu
  let wu0 := sndT zwu
  let w0 := fstT wu0
  let u0 := sndT wu0
  let qF := fstT (fstT nd)
  let rs := sndT (fstT nd)
  let nG := fstT (sndT nd)
  let dPm := sndT (sndT nd)
  let Pm := sndT dPm
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dPm
  let P := fstT Pm
  let m := sndT Pm
  let ws := polyNewtonRoot q F R S N G d P m w0 u0 (var 0)
  let us := polyNewtonInv q F R S N G d P m w0 u0 (var 0)
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := fstT (sndT (sndT (var 1)))
  let zp := sndT (sndT (sndT (var 1)))
  let zk := polyModMul q F R S N G d z zp
  let fw := polyCompMod q F R S N G d P ws m
  let h := polyNeg q F N (polyModMul q F R S N G d us fw)
  let Q := polyCompModTaylorQuot q F R S N G d P ws h m
  let D := polyCompModFirstQuot q F R S N G d (polyDeriv q F N P) ws h (monus m one)
  let e := jetAdd q F N b
    (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d D us))
  let a1 := jetAdd q F N (polyModMul q F R S N G d b a)
    (polyModMul q F R S N G d
      (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d us a)) Q)
  let b1 := polyModMul q F R S N G d e e
  let c1 := polyMod q F R S N G d
    (jetAdd q F N c
      (polyModMul q F R S N G d zp (polyNeg q F N (polyModMul q F R S N G d us a))))
  let zp1 := polyModMul q F R S N G d zp zk
  pairT a1 (pairT b1 (pairT c1 zp1))

private def polyNewtonCert (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : PTm n :=
  ap2 (rec2 polyNewtonCertStart polyNewtonCertStep) s
    (polyNewtonCertData q F R S N G d P m z w0 u0 a0 b0)
omit [Coefficients] in
ipra_subst polyNewtonCert [subst_ap2, subst_polyNewtonCertData]

/-- Residual witness `a_s` with `P(w_s) ≡ (z · zp_s) · a_s (mod G, T^N)`. -/
def polyNewtonWitA (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : PTm n :=
  fstT (polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 s)
omit [Coefficients] in
ipra_subst polyNewtonWitA [subst_polyNewtonCert]

/-- Inverse-defect witness `b_s` with `1 - P'(w_s) · u_s ≡ (z · zp_s) · b_s (mod G, T^N)`. -/
def polyNewtonWitB (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : PTm n :=
  fstT (sndT (polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 s))
omit [Coefficients] in
ipra_subst polyNewtonWitB [subst_polyNewtonCert]

/-- Lift-difference witness `c_s` with `w_s ≡ w_0 + z · c_s (mod G, T^N)`. -/
def polyNewtonWitC (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : PTm n :=
  fstT (sndT (sndT (polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst polyNewtonWitC [subst_polyNewtonCert]

/-- Cofactor witness `zp_s` with `z · zp_s ≡ z^(2^s) (mod G, T^N)`. -/
def polyNewtonWitZp (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : PTm n :=
  sndT (sndT (sndT (polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst polyNewtonWitZp [subst_polyNewtonCert]

private theorem poly_newtonCert_zero (q F R S N G d P m z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 zero ≐
      pairT a0 (pairT b0 (pairT (jetZero q F N) (jetUnit q F R S N))) := by
  refine (rec2_zero polyNewtonCertStart polyNewtonCertStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyNewtonCertStart
    (polyNewtonCertData q F R S N G d P m z w0 u0 a0 b0) ≐ _
  ipra_eval [inst1, polyNewtonCertStart, polyNewtonCertData]

private theorem poly_newtonCert_succ (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    let ws := polyNewtonRoot q F R S N G d P m w0 u0 s
    let us := polyNewtonInv q F R S N G d P m w0 u0 s
    let a := polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 s
    let b := polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 s
    let c := polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 s
    let zp := polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 s
    let zk := polyModMul q F R S N G d z zp
    let h := polyNeg q F N (polyModMul q F R S N G d us (polyCompMod q F R S N G d P ws m))
    let Q := polyCompModTaylorQuot q F R S N G d P ws h m
    let D := polyCompModFirstQuot q F R S N G d (polyDeriv q F N P) ws h (monus m one)
    let e := jetAdd q F N b
      (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d D us))
    let a1 := jetAdd q F N (polyModMul q F R S N G d b a)
      (polyModMul q F R S N G d
        (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d us a)) Q)
    let b1 := polyModMul q F R S N G d e e
    let c1 := polyMod q F R S N G d
      (jetAdd q F N c
        (polyModMul q F R S N G d zp (polyNeg q F N (polyModMul q F R S N G d us a))))
    let zp1 := polyModMul q F R S N G d zp zk
    Γ ⊢[PRAAx] polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 (succ s) ≐
      pairT a1 (pairT b1 (pairT c1 zp1)) := by
  refine (rec2_succ polyNewtonCertStart polyNewtonCertStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyNewtonCertStep s
    (polyNewtonCert q F R S N G d P m z w0 u0 a0 b0 s)
    (polyNewtonCertData q F R S N G d P m z w0 u0 a0 b0) ≐ _
  ipra_eval [polyNewtonCertStep, polyNewtonCertData, polyNewtonData,
    subst_jetAdd, subst_polyMod, subst_polyModMul, subst_polyNeg, subst_polyCompMod,
    subst_polyDeriv, subst_polyCompModTaylorQuot, subst_polyCompModFirstQuot,
    subst_polyNewtonRoot, subst_polyNewtonInv]

theorem poly_newtonWitA_zero (q F R S N G d P m z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 zero ≐ a0 :=
  (congrFst (poly_newtonCert_zero q F R S N G d P m z w0 u0 a0 b0)).eqTrans (fst_pair _ _)

theorem poly_newtonWitB_zero (q F R S N G d P m z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 zero ≐ b0 :=
  (congrFst (congrSnd (poly_newtonCert_zero q F R S N G d P m z w0 u0 a0 b0))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem poly_newtonWitC_zero (q F R S N G d P m z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 zero ≐ jetZero q F N :=
  (congrFst (congrSnd (congrSnd (poly_newtonCert_zero q F R S N G d P m z w0 u0 a0 b0)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem poly_newtonWitZp_zero (q F R S N G d P m z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 zero ≐ jetUnit q F R S N :=
  (congrSnd (congrSnd (congrSnd (poly_newtonCert_zero q F R S N G d P m z w0 u0 a0 b0)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem poly_newtonWitA_succ (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    let ws := polyNewtonRoot q F R S N G d P m w0 u0 s
    let us := polyNewtonInv q F R S N G d P m w0 u0 s
    let a := polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 s
    let b := polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 s
    let h := polyNeg q F N (polyModMul q F R S N G d us (polyCompMod q F R S N G d P ws m))
    let Q := polyCompModTaylorQuot q F R S N G d P ws h m
    Γ ⊢[PRAAx] polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 (succ s) ≐
      jetAdd q F N (polyModMul q F R S N G d b a)
        (polyModMul q F R S N G d
          (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d us a)) Q) :=
  (congrFst (poly_newtonCert_succ q F R S N G d P m z w0 u0 a0 b0 s)).eqTrans (fst_pair _ _)

theorem poly_newtonWitB_succ (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    let ws := polyNewtonRoot q F R S N G d P m w0 u0 s
    let us := polyNewtonInv q F R S N G d P m w0 u0 s
    let a := polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 s
    let b := polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 s
    let h := polyNeg q F N (polyModMul q F R S N G d us (polyCompMod q F R S N G d P ws m))
    let D := polyCompModFirstQuot q F R S N G d (polyDeriv q F N P) ws h (monus m one)
    let e := jetAdd q F N b
      (polyModMul q F R S N G d (polyModMul q F R S N G d us a) (polyModMul q F R S N G d D us))
    Γ ⊢[PRAAx] polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 (succ s) ≐
      polyModMul q F R S N G d e e :=
  (congrFst (congrSnd (poly_newtonCert_succ q F R S N G d P m z w0 u0 a0 b0 s))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem poly_newtonWitC_succ (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    let us := polyNewtonInv q F R S N G d P m w0 u0 s
    let a := polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 s
    let c := polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 s
    let zp := polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 (succ s) ≐
      polyMod q F R S N G d
        (jetAdd q F N c
          (polyModMul q F R S N G d zp (polyNeg q F N (polyModMul q F R S N G d us a)))) :=
  (congrFst (congrSnd (congrSnd (poly_newtonCert_succ q F R S N G d P m z w0 u0 a0 b0 s)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem poly_newtonWitZp_succ (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    let zp := polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 (succ s) ≐
      polyModMul q F R S N G d zp (polyModMul q F R S N G d z zp) :=
  (congrSnd (congrSnd (congrSnd (poly_newtonCert_succ q F R S N G d P m z w0 u0 a0 b0 s)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

/-- Quantifier-free quadratic Newton invariant in `(R[T]/(T^N))/(G)` at step `s`. -/
def polyHenselInvFm (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) : Fm PTm n :=
  let ws := polyNewtonRoot q F R S N G d P m w0 u0 s
  let us := polyNewtonInv q F R S N G d P m w0 u0 s
  let a := polyNewtonWitA q F R S N G d P m z w0 u0 a0 b0 s
  let b := polyNewtonWitB q F R S N G d P m z w0 u0 a0 b0 s
  let c := polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 s
  let zp := polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 s
  let zk := polyModMul q F R S N G d z zp
  polyTrunc q F N ws d ≐ ws ⋏
  polyTrunc q F N us d ≐ us ⋏
  polyTrunc q F N c d ≐ c ⋏
  polyCompMod q F R S N G d P ws m ≐ polyModMul q F R S N G d zk a ⋏
  polySub q F N (jetUnit q F R S N)
    (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) ws (monus m one)) us) ≐
    polyModMul q F R S N G d zk b ⋏
  ws ≐ jetAdd q F N w0 (polyModMul q F R S N G d z c) ⋏
  zk ≐ polyModPow q F R S N G d z (pw two s)

theorem subst_polyHenselInvFm {k : ℕ} (σ : Fin n → PTm k)
    (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    Fm.subst (polyHenselInvFm q F R S N G d P m z w0 u0 a0 b0 s) σ =
      polyHenselInvFm (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ N) (Syn.subst σ G) (Syn.subst σ d) (Syn.subst σ P) (Syn.subst σ m)
        (Syn.subst σ z) (Syn.subst σ w0) (Syn.subst σ u0) (Syn.subst σ a0) (Syn.subst σ b0)
        (Syn.subst σ s) := by
  simp only [polyHenselInvFm, Fm.subst_and, Fm.subst_eq, subst_polyTrunc,
    subst_polyNewtonRoot, subst_polyNewtonInv, subst_polyNewtonWitA, subst_polyNewtonWitB,
    subst_polyNewtonWitC, subst_polyNewtonWitZp, subst_polyModPow, subst_polyCompMod,
    subst_polyDeriv, subst_polyModMul, subst_polySub, subst_jetUnit, subst_jetAdd, pw,
    subst_ap2, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
    PTm.subst_monus, one, two]

private theorem polyHenselInvFm_QF (q F R S N G d P m z w0 u0 a0 b0 s : PTm n) :
    (polyHenselInvFm q F R S N G d P m z w0 u0 a0 b0 s).QF := by
  simp [polyHenselInvFm, Fm.QF]

/-- Iterated quadratic invariant across all Newton–Schulz steps `s`. -/
theorem poly_hensel_newton_invariant [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m z w0 u0 a0 b0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hw0 : Γ ⊢[PRAAx] polyTrunc q F N w0 d ≐ w0)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 d ≐ u0)
    (hf0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w0 m ≐ polyModMul q F R S N G d z a0)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
      polyModMul q F R S N G d z b0) :
    Γ ⊢[PRAAx] polyHenselInvFm q F R S N G d P m z w0 u0 a0 b0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_polyHenselInvFm, polyHenselInvFm_QF]
  · have hwz := poly_newtonRoot_zero (Γ := Γ) q F R S N G d P m w0 u0
    have huz := poly_newtonInv_zero (Γ := Γ) q F R S N G d P m w0 u0
    have haz := poly_newtonWitA_zero (Γ := Γ) q F R S N G d P m z w0 u0 a0 b0
    have hbz := poly_newtonWitB_zero (Γ := Γ) q F R S N G d P m z w0 u0 a0 b0
    have hcz := poly_newtonWitC_zero (Γ := Γ) q F R S N G d P m z w0 u0 a0 b0
    have hzpz := poly_newtonWitZp_zero (Γ := Γ) q F R S N G d P m z w0 u0 a0 b0
    have hzk0 : Γ ⊢[PRAAx] polyModMul q F R S N G d z
        (polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 zero) ≐ polyMod q F R S N G d z :=
      (poly_modMul_congr q F R S N G d (.eqRefl z) hzpz).eqTrans
        (poly_modMul_unit_right q F R S N G d z hq hF hR hG hd)
    have hzpow0 : Γ ⊢[PRAAx] polyModPow q F R S N G d z (pw two zero) ≐ polyMod q F R S N G d z :=
      (poly_modPow_congr q F R S N G d (.eqRefl z) (pw_zero two)).eqTrans
        (poly_modPow_one q F R S N G d z hq hF hR hG hd)
    have hw0_red := poly_red_of_trunc q F N w0 d pos hw0
    refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_)))))
    · exact (poly_trunc_congr q F N hwz (.eqRefl d)).eqTrans (hw0.eqTrans hwz.eqSymm)
    · exact (poly_trunc_congr q F N huz (.eqRefl d)).eqTrans (hu0.eqTrans huz.eqSymm)
    · exact (poly_trunc_congr q F N hcz (.eqRefl d)).eqTrans
        ((poly_trunc_zero q F N d pos).eqTrans hcz.eqSymm)
    · refine (poly_compMod_congr q F R S N G d (.eqRefl P) hwz (.eqRefl m)).eqTrans ?_
      exact hf0.eqTrans
        ((poly_modMul_mod_left q F R S N G d z a0 hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d hzk0.eqSymm haz.eqSymm))
    · refine (poly_sub_congr q F N (.eqRefl _)
        (poly_modMul_congr q F R S N G d
          (poly_compMod_congr q F R S N G d (.eqRefl _) hwz (.eqRefl _)) huz)).eqTrans ?_
      exact hinv0.eqTrans
        ((poly_modMul_mod_left q F R S N G d z b0 hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d hzk0.eqSymm hbz.eqSymm))
    · exact hwz.eqTrans ((poly_add_zero q F N w0 pos hw0_red).eqSymm.eqTrans
        (jet_add_congr q F N (.eqRefl w0) ((poly_modMul_zero_right q F R S N G d z hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d (.eqRefl z) hcz.eqSymm))))
    · exact hzk0.eqTrans hzpow0.eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hmN] using [subst_polyHenselInvFm]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, P, m, z, w0, u0, a0, b0]
    unfold polyHenselInvFm at ih
    have hws_tr := ih.andE₁
    have hfa := ih.andE₂.andE₂.andE₂.andE₁
    have hinvb := ih.andE₂.andE₂.andE₂.andE₂.andE₁
    have hwc := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hzkp := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    let ws := polyNewtonRoot q' F' R' S' N' G' d' P' m' w0' u0' k
    let us := polyNewtonInv q' F' R' S' N' G' d' P' m' w0' u0' k
    let a := polyNewtonWitA q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    let b := polyNewtonWitB q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    let c := polyNewtonWitC q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    let zp := polyNewtonWitZp q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    let c1 := polyNewtonWitC q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' (succ k)
    let mul := polyModMul q' F' R' S' N' G' d'
    let zk := mul z' zp
    let zk1 := mul z' (polyNewtonWitZp q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' (succ k))
    have hw_succ := poly_newtonRoot_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' w0' u0' k
    have hu_succ := poly_newtonInv_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' w0' u0' k
    have ha_succ := poly_newtonWitA_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    have hb_succ := poly_newtonWitB_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    have hc_succ := poly_newtonWitC_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    have hzp_succ := poly_newtonWitZp_succ (Γ := Δ) q' F' R' S' N' G' d' P' m' z' w0' u0' a0' b0' k
    have hstep := poly_newton_step_quadratic (Γ := Δ) q' F' R' S' N' G' d' P' m' ws us zk a b
      hq hF hR hG hd h2d hmN hws_tr hfa hinvb
    have hzk_sq : Δ ⊢[PRAAx] mul zk zk ≐ zk1 :=
      (poly_modMul_assoc q' F' R' S' N' G' d' z' zp zk hq hF hR hG h2d).eqTrans
        (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl z') hzp_succ.eqSymm)
    have hzk1_pow : Δ ⊢[PRAAx] zk1 ≐ polyModPow q' F' R' S' N' G' d' z' (pw two (succ k)) :=
      hzk_sq.eqSymm.eqTrans
        ((poly_modMul_congr q' F' R' S' N' G' d' hzkp hzkp).eqTrans
          (hrl_modPow_pw_two_succ q' F' R' S' N' G' d' z' k hq hF hR hG hd h2d))
    refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ hzk1_pow)))))
    · exact (poly_trunc_congr q' F' N' hw_succ (.eqRefl d')).eqTrans
        (hstep.andE₁.eqTrans hw_succ.eqSymm)
    · exact (poly_trunc_congr q' F' N' hu_succ (.eqRefl d')).eqTrans
        (hstep.andE₂.andE₁.eqTrans hu_succ.eqSymm)
    · exact (poly_trunc_congr q' F' N' hc_succ (.eqRefl d')).eqTrans
        ((poly_mod_trunc q' F' R' S' N' G' d' _ hq hF hR hG).eqTrans hc_succ.eqSymm)
    · exact (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl P') hw_succ (.eqRefl m')).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₁.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' hzk_sq ha_succ.eqSymm))
    · exact (poly_sub_congr q' F' N' (.eqRefl _)
        (poly_modMul_congr q' F' R' S' N' G' d'
          (poly_compMod_congr q' F' R' S' N' G' d' (.eqRefl _) hw_succ (.eqRefl _)) hu_succ)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' hzk_sq hb_succ.eqSymm))
    · let neg_ua := polyNeg q' F' N' (mul us a)
      have hzc_eq : Δ ⊢[PRAAx] jetAdd q' F' N' (mul z' c) (mul zk neg_ua) ≐ mul z' c1 :=
        (jet_add_congr q' F' N' (.eqRefl (mul z' c))
          (poly_modMul_assoc q' F' R' S' N' G' d' z' zp neg_ua hq hF hR hG h2d)).eqTrans
          ((poly_modMul_add_right q' F' R' S' N' G' d' z' c (mul zp neg_ua) hq hF hR hG).eqSymm.eqTrans
            ((poly_modMul_mod_right q' F' R' S' N' G' d' z' _ hq hF hR hG).eqSymm.eqTrans
              (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl z') hc_succ.eqSymm)))
      refine hw_succ.eqTrans (hstep.andE₂.andE₂.andE₁.eqTrans ?_)
      refine (jet_add_congr q' F' N' hwc (.eqRefl (mul zk neg_ua))).eqTrans ?_
      exact (jet_add_assoc q' F' N' w0' (mul z' c) (mul zk neg_ua) pos).eqTrans
        (jet_add_congr q' F' N' (.eqRefl w0') hzc_eq)

/-- Constructive Hensel root and derivative-inverse lifting modulo `(G, T^N)` whenever `z^t ≡ 0`. -/
theorem poly_hensel_exact_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m z t w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hzt : Γ ⊢[PRAAx] polyModPow q F R S N G d z t ≐ jetZero q F N)
    (hw0 : Γ ⊢[PRAAx] polyTrunc q F N w0 d ≐ w0)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 d ≐ u0)
    (hf0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w0 m ≐ polyModMul q F R S N G d z a0)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
      polyModMul q F R S N G d z b0) :
    let W := polyNewtonRoot q F R S N G d P m w0 u0 t
    let U := polyNewtonInv q F R S N G d P m w0 u0 t
    let C := polyNewtonWitC q F R S N G d P m z w0 u0 a0 b0 t
    Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W ⋏
      polyTrunc q F N U d ≐ U ⋏
      polyTrunc q F N C d ≐ C ⋏
      polyCompMod q F R S N G d P W m ≐ jetZero q F N ⋏
      polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐
        jetUnit q F R S N ⋏
      W ≐ jetAdd q F N w0 (polyModMul q F R S N G d z C) := by
  intro W U C
  have pos := le_trans Common.one_le_two hq
  have hinv := poly_hensel_newton_invariant q F R S N G d P m z w0 u0 a0 b0 t
    hq hF hR hG hd h2d hmN hw0 hu0 hf0 hinv0
  unfold polyHenselInvFm at hinv
  have hW_tr := hinv.andE₁
  have hU_tr := hinv.andE₂.andE₁
  have hC_tr := hinv.andE₂.andE₂.andE₁
  have hfa := hinv.andE₂.andE₂.andE₂.andE₁
  have hinvb := hinv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hwc := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hzkp := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  let zp := polyNewtonWitZp q F R S N G d P m z w0 u0 a0 b0 t
  let zk := polyModMul q F R S N G d z zp
  have hzk0 : Γ ⊢[PRAAx] zk ≐ jetZero q F N :=
    hzkp.eqTrans (hrl_modPow_zero_ge q F R S N G d z t (pw two t) hq hF hR hG hd h2d hzt (le_pw_two t))
  have hfW : Γ ⊢[PRAAx] polyCompMod q F R S N G d P W m ≐ jetZero q F N :=
    hfa.eqTrans ((poly_modMul_congr q F R S N G d hzk0 (.eqRefl _)).eqTrans
      (poly_modMul_zero_left q F R S N G d _ hq hF hR hG))
  have hsub0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U) ≐
      jetZero q F N :=
    hinvb.eqTrans ((poly_modMul_congr q F R S N G d hzk0 (.eqRefl _)).eqTrans
      (poly_modMul_zero_left q F R S N G d _ hq hF hR hG))
  have hunitW : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐ jetUnit q F R S N :=
    (hrl_eq_of_sub_zero q F N (jetUnit q F R S N) _ pos
      (hrl_unit_red q F R S N hq hF hR)
      (poly_modMul_red q F R S N G d _ U hq hF hR hG) hsub0).eqSymm
  exact .andI hW_tr (.andI hU_tr (.andI hC_tr (.andI hfW (.andI hunitW hwc))))

/-- Uniqueness of reduced roots modulo `(G, T^N)` given a unit derivative and nilpotent difference. -/
theorem poly_hensel_root_unique_of_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m z t A B U W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hzt : Γ ⊢[PRAAx] polyModPow q F R S N G d z t ≐ jetZero q F N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B d ≐ B)
    (hfA : Γ ⊢[PRAAx] polyCompMod q F R S N G d P A m ≐ jetZero q F N)
    (hfB : Γ ⊢[PRAAx] polyCompMod q F R S N G d P B m ≐ jetZero q F N)
    (hunit : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one)) U ≐ jetUnit q F R S N)
    (hdiff : Γ ⊢[PRAAx] polySub q F N B A ≐ polyModMul q F R S N G d z W) :
    Γ ⊢[PRAAx] B ≐ A := by
  have pos := le_trans Common.one_le_two hq
  let mul := polyModMul q F R S N G d
  let H := polySub q F N B A
  let df := polyCompMod q F R S N G d (polyDeriv q F N P) A (monus m one)
  let Q := polyCompModTaylorQuot q F R S N G d P A H m
  have hA_red := poly_red_of_trunc q F N A d pos hA
  have hB_red := poly_red_of_trunc q F N B d pos hB
  have hH_tr := poly_trunc_sub q F N B A d pos hB hA
  have hH_red := poly_red_of_trunc q F N H d pos hH_tr
  have hAH_eq : Γ ⊢[PRAAx] jetAdd q F N A H ≐ B :=
    (jet_add_comm q F N A H).eqTrans (poly_sub_add_cancel q F N B A pos hB_red hA_red)
  have hf_sum : Γ ⊢[PRAAx] polyCompMod q F R S N G d P (jetAdd q F N A H) m ≐ jetZero q F N :=
    (poly_compMod_congr q F R S N G d (.eqRefl P) hAH_eq (.eqRefl m)).eqTrans hfB
  have hQuadSum_tr : Γ ⊢[PRAAx] polyTrunc q F N
      (jetAdd q F N (polyCompMod q F R S N G d P A m)
        (jetAdd q F N (mul df H) (mul (polyModPow q F R S N G d H two) Q))) d ≐
      jetAdd q F N (polyCompMod q F R S N G d P A m)
        (jetAdd q F N (mul df H) (mul (polyModPow q F R S N G d H two) Q)) :=
    poly_trunc_add q F N _ _ d pos
      (poly_compMod_trunc q F R S N G d P A m hq hF hR hG)
      (poly_trunc_add q F N _ _ d pos
        (poly_modMul_trunc q F R S N G d df H hq hF hR hG)
        (poly_modMul_trunc q F R S N G d (polyModPow q F R S N G d H two) Q hq hF hR hG))
  have hquad0 : Γ ⊢[PRAAx] jetAdd q F N (mul df H) (mul (polyModPow q F R S N G d H two) Q) ≐
      jetZero q F N := by
    have hT := (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hQuadSum_tr).eqSymm.eqTrans
      ((poly_compMod_taylor q F R S N G d P A H m hq hF hR hG h2d hmN).eqSymm.eqTrans hf_sum)
    have hadd_red := poly_add_red q F N (mul df H) (mul (polyModPow q F R S N G d H two) Q) pos
      (poly_modMul_red q F R S N G d df H hq hF hR hG)
      (poly_modMul_red q F R S N G d (polyModPow q F R S N G d H two) Q hq hF hR hG)
    exact (poly_zero_add q F N _ pos hadd_red).eqSymm.eqTrans
      ((jet_add_congr q F N hfA.eqSymm (.eqRefl _)).eqTrans hT)
  have hu_quad0 : Γ ⊢[PRAAx] jetAdd q F N (mul U (mul df H))
      (mul U (mul (polyModPow q F R S N G d H two) Q)) ≐ jetZero q F N :=
    (poly_modMul_add_right q F R S N G d U _ _ hq hF hR hG).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d (.eqRefl U) hquad0).eqTrans
        (poly_modMul_zero_right q F R S N G d U hq hF hR hG))
  have hterm1 : Γ ⊢[PRAAx] mul U (mul df H) ≐ H :=
    (poly_modMul_assoc q F R S N G d U df H hq hF hR hG h2d).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d
        ((poly_modMul_comm q F R S N G d U df hq hF).eqTrans hunit) (.eqRefl H)).eqTrans
        ((poly_modMul_unit_left q F R S N G d H hq hF hR hG hd).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d H hq hF hR hG hH_tr)))
  let Pfac := mul W (mul U Q)
  let M := mul z Pfac
  have hterm2 : Γ ⊢[PRAAx] mul U (mul (polyModPow q F R S N G d H two) Q) ≐ mul H M := by
    refine (poly_modMul_congr q F R S N G d (.eqRefl U)
      (poly_modMul_congr q F R S N G d
        (hrl_modPow_two_eq_mul_self q F R S N G d H hq hF hR hG hd) (.eqRefl Q))).eqTrans ?_
    refine (poly_modMul_congr q F R S N G d (.eqRefl U)
      (poly_modMul_assoc q F R S N G d H H Q hq hF hR hG h2d)).eqTrans ?_
    refine (hrl_modMul_assoc_swap12 q F R S N G d U H (mul H Q) hq hF hR hG h2d).eqTrans ?_
    refine poly_modMul_congr q F R S N G d (.eqRefl H) ?_
    refine (hrl_modMul_assoc_swap12 q F R S N G d U H Q hq hF hR hG h2d).eqTrans ?_
    exact (poly_modMul_congr q F R S N G d hdiff (.eqRefl (mul U Q))).eqTrans
      (poly_modMul_assoc q F R S N G d z W (mul U Q) hq hF hR hG h2d)
  have hsum_zero : Γ ⊢[PRAAx] jetAdd q F N H (mul H M) ≐ jetZero q F N :=
    (jet_add_congr q F N hterm1.eqSymm hterm2.eqSymm).eqTrans hu_quad0
  have hM_red := poly_modMul_red q F R S N G d z Pfac hq hF hR hG
  have hHM_red := poly_modMul_red q F R S N G d H M hq hF hR hG
  have hPfac_red := poly_modMul_red q F R S N G d W (mul U Q) hq hF hR hG
  have hfix : Γ ⊢[PRAAx] mul H (polyNeg q F N M) ≐ H :=
    (poly_modMul_neg_right q F R S N G d H M hq hF hR hG hM_red).eqTrans
      ((poly_zero_sub q F N (mul H M) pos).eqSymm.eqTrans
        ((poly_sub_congr q F N hsum_zero.eqSymm (.eqRefl (mul H M))).eqTrans
          (poly_add_sub_cancel q F N H (mul H M) pos hH_red hHM_red)))
  have hnegM_eq : Γ ⊢[PRAAx] polyNeg q F N M ≐ mul z (polyNeg q F N Pfac) :=
    (poly_modMul_neg_right q F R S N G d z Pfac hq hF hR hG hPfac_red).eqSymm
  have hnegM_t : Γ ⊢[PRAAx] polyModPow q F R S N G d (polyNeg q F N M) t ≐ jetZero q F N :=
    (poly_modPow_congr q F R S N G d hnegM_eq (.eqRefl t)).eqTrans
      ((poly_modPow_mul q F R S N G d z (polyNeg q F N Pfac) t hq hF hR hG hd h2d).eqTrans
        ((poly_modMul_congr q F R S N G d hzt (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)))
  have hH0 := poly_mod_nakayama_zero q F R S N G d H (polyNeg q F N M) t
    hq hF hR hG hd h2d hH_tr (poly_neg_red q F N M pos) hnegM_t hfix
  exact hrl_eq_of_sub_zero q F N B A pos hB_red hA_red hH0

/-- Uniqueness of reduced Hensel roots modulo `(G, T^N)` sharing `(w0, u0)` modulo `(z)` with `z^t ≡ 0`. -/
theorem poly_hensel_root_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m z t w0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hmN : Γ ⊢[PRAAx] le m N)
    (hzt : Γ ⊢[PRAAx] polyModPow q F R S N G d z t ≐ jetZero q F N)
    (hw0_red : Γ ⊢[PRAAx] jetScale q F N one w0 ≐ w0)
    (hv_tr : Γ ⊢[PRAAx] polyTrunc q F N v d ≐ v)
    (hw_tr : Γ ⊢[PRAAx] polyTrunc q F N w d ≐ w)
    (hfv : Γ ⊢[PRAAx] polyCompMod q F R S N G d P v m ≐ jetZero q F N)
    (hfw : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w m ≐ jetZero q F N)
    (hv0 : Γ ⊢[PRAAx] v ≐ jetAdd q F N w0 (polyModMul q F R S N G d z c1))
    (hw0_eq : Γ ⊢[PRAAx] w ≐ jetAdd q F N w0 (polyModMul q F R S N G d z c2))
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
      polyModMul q F R S N G d z b0) :
    Γ ⊢[PRAAx] w ≐ v := by
  have pos := le_trans Common.one_le_two hq
  let mul := polyModMul q F R S N G d
  let unit := jetUnit q F R S N
  let P' := polyDeriv q F N P
  let df0 := polyCompMod q F R S N G d P' w0 (monus m one)
  let dfv := polyCompMod q F R S N G d P' v (monus m one)
  let mc1 := polyMod q F R S N G d c1
  let mc2 := polyMod q F R S N G d c2
  have hmc1_red := poly_mod_red q F R S N G d c1 hq hF hR hG
  have hdiff_mod : Γ ⊢[PRAAx] polySub q F N w v ≐ polySub q F N (mul z mc2) (mul z mc1) :=
    (poly_sub_congr q F N hw0_eq hv0).eqTrans
      ((hrl_add_sub_add_cancel_left q F N w0 (mul z c2) (mul z c1) pos hw0_red
        (poly_modMul_red q F R S N G d z c2 hq hF hR hG)
        (poly_modMul_red q F R S N G d z c1 hq hF hR hG)).eqTrans
        (poly_sub_congr q F N
          (poly_modMul_mod_right q F R S N G d z c2 hq hF hR hG).eqSymm
          (poly_modMul_mod_right q F R S N G d z c1 hq hF hR hG).eqSymm))
  have hdiff : Γ ⊢[PRAAx] polySub q F N w v ≐ mul z (polySub q F N mc2 mc1) :=
    hdiff_mod.eqTrans (poly_modMul_sub_right q F R S N G d z mc2 mc1 hq hF hR hG hmc1_red).eqSymm
  let D1 := polyCompModFirstQuot q F R S N G d P' w0 (mul z c1) (monus m one)
  have hdf_tr := poly_compMod_trunc q F R S N G d P' w0 (monus m one) hq hF hR hG
  have hderiv_add : Γ ⊢[PRAAx] dfv ≐ jetAdd q F N df0 (mul (mul z c1) D1) :=
    (poly_compMod_congr q F R S N G d (.eqRefl P') hv0 (.eqRefl _)).eqTrans
      ((poly_compMod_add_first q F R S N G d P' w0 (mul z c1) (monus m one) hq hF hR hG h2d).eqTrans
        (poly_mod_eq_self_of_trunc q F R S N G d (jetAdd q F N df0 (mul (mul z c1) D1))
          hq hF hR hG
          (poly_trunc_add q F N df0 (mul (mul z c1) D1) d pos hdf_tr
            (poly_modMul_trunc q F R S N G d (mul z c1) D1 hq hF hR hG))))
  let Q1 := mul c1 (mul D1 u0)
  have hdfvu_eq : Γ ⊢[PRAAx] mul dfv u0 ≐ jetAdd q F N (mul df0 u0) (mul z Q1) :=
    (poly_modMul_congr q F R S N G d hderiv_add (.eqRefl u0)).eqTrans
      ((poly_modMul_add_left q F R S N G d df0 (mul (mul z c1) D1) u0 hq hF hR hG).eqTrans
        (jet_add_congr q F N (.eqRefl (mul df0 u0))
          ((poly_modMul_assoc q F R S N G d (mul z c1) D1 u0 hq hF hR hG h2d).eqTrans
            (poly_modMul_assoc q F R S N G d z c1 (mul D1 u0) hq hF hR hG h2d))))
  let B := polySub q F N unit (mul dfv u0)
  let E := polySub q F N b0 Q1
  have hB_eq : Γ ⊢[PRAAx] B ≐ mul z E :=
    (poly_sub_congr q F N (.eqRefl unit) hdfvu_eq).eqTrans
      ((jet_add_congr q F N (.eqRefl unit) (poly_neg_add q F N (mul df0 u0) (mul z Q1) pos)).eqTrans
        ((jet_add_assoc q F N unit (polyNeg q F N (mul df0 u0)) (polyNeg q F N (mul z Q1)) pos).eqSymm.eqTrans
          ((jet_add_congr q F N hinv0
            (poly_modMul_neg_right q F R S N G d z Q1 hq hF hR hG
              (poly_modMul_red q F R S N G d c1 (mul D1 u0) hq hF hR hG)).eqSymm).eqTrans
            (poly_modMul_add_right q F R S N G d z b0 (polyNeg q F N Q1) hq hF hR hG).eqSymm)))
  have hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d B t ≐ jetZero q F N :=
    (poly_modPow_congr q F R S N G d hB_eq (.eqRefl t)).eqTrans
      ((poly_modPow_mul q F R S N G d z E t hq hF hR hG hd h2d).eqTrans
        ((poly_modMul_congr q F R S N G d hzt (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)))
  let U := mul u0 (polyModGeoSum q F R S N G d B t)
  have hunit := poly_mod_unit_lift q F R S N G d dfv u0 t hq hF hR hG hd h2d hBt
  exact poly_hensel_root_unique_of_unit q F R S N G d P m z t v w U (polySub q F N mc2 mc1)
    hq hF hR hG hd h2d hmN hzt hv_tr hw_tr hfv hfw hunit hdiff

/-! ## Section 4: Functoriality, Divisor Projection, Scalar Evaluation & Specializations -/

theorem jet_map_polyNewtonNextRoot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w u : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyNewtonNextRoot q₁ F₁ R₁ S₁ N G d P m w u) ≐
      polyNewtonNextRoot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) m (jetMap φ N x w) (jetMap φ N x u) := by
  unfold polyNewtonNextRoot
  refine (jet_map_polyMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
  refine poly_mod_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d ?_
  refine (jet_map_polySub φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N w _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans ?_
  refine poly_sub_congr q₂ F₂ N (.eqRefl _) ?_
  refine (jet_map_polyModMul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d u _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
  exact poly_modMul_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (.eqRefl _)
    (jet_map_polyCompMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P w m
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN)

theorem jet_map_polyNewtonNextInv [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w u : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyNewtonNextInv q₁ F₁ R₁ S₁ N G d P m w u) ≐
      polyNewtonNextInv q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) m (jetMap φ N x w) (jetMap φ N x u) := by
  have hm1N : Γ ⊢[PRAAx] le (monus m one) N := le_trans (Common.monus_le_self m one) hmN
  unfold polyNewtonNextInv
  refine (jet_map_polyModMul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d u _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
  refine poly_modMul_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (.eqRefl _) ?_
  refine (jet_map_polySub φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N _ _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans ?_
  refine poly_sub_congr q₂ F₂ N
    ((jet_map_scale_of_hom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N two (jetUnit q₁ F₁ R₁ S₁ N)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans
      (jet_scale_congr q₂ F₂ N (.eqRefl two) (jet_map_unit φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ))) ?_
  refine (jet_map_polyModMul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d _ u
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
  refine poly_modMul_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d ?_ (.eqRefl _)
  refine (jet_map_polyCompMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d (polyDeriv q₁ F₁ N P) _ (monus m one)
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hm1N).eqTrans ?_
  exact poly_compMod_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
    (jet_map_polyDeriv φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N P hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ)
    (jet_map_polyNewtonNextRoot φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w u
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN)
    (.eqRefl _)

private theorem hrl_jet_map_polyNewtonPair [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w0 u0 s : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx]
      jetMap φ N x (polyNewtonRoot q₁ F₁ R₁ S₁ N G d P m w0 u0 s) ≐
        polyNewtonRoot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0) s ⋏
      jetMap φ N x (polyNewtonInv q₁ F₁ R₁ S₁ N G d P m w0 u0 s) ≐
        polyNewtonInv q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0) s := by
  ipra_induct s using [subst_jetMap, subst_polyNewtonRoot, subst_polyNewtonInv]
  · exact .andI
      ((jet_map_congr φ N x (poly_newtonRoot_zero q₁ F₁ R₁ S₁ N G d P m w0 u0)).eqTrans
        (poly_newtonRoot_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0)).eqSymm)
      ((jet_map_congr φ N x (poly_newtonInv_zero q₁ F₁ R₁ S₁ N G d P m w0 u0)).eqTrans
        (poly_newtonInv_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0)).eqSymm)
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG, hmN] using
      [subst_jetMap, subst_polyNewtonRoot, subst_polyNewtonInv]
    ipra_scope k sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, P, m, w0, u0]
    refine .andI ?_ ?_
    · refine (jet_map_congr φ N' x' (poly_newtonRoot_succ q₁' F₁' R₁' S₁' N' G' d' P' m' w0' u0' k)).eqTrans ?_
      refine (jet_map_polyNewtonNextRoot φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' P' m' _ _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN).eqTrans ?_
      exact (poly_newtonNextRoot_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' P') m'
        ih.andE₁ ih.andE₂).eqTrans
        (poly_newtonRoot_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' P') m'
          (jetMap φ N' x' w0') (jetMap φ N' x' u0') k).eqSymm
    · refine (jet_map_congr φ N' x' (poly_newtonInv_succ q₁' F₁' R₁' S₁' N' G' d' P' m' w0' u0' k)).eqTrans ?_
      refine (jet_map_polyNewtonNextInv φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' P' m' _ _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN).eqTrans ?_
      exact (poly_newtonNextInv_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' P') m'
        ih.andE₁ ih.andE₂).eqTrans
        (poly_newtonInv_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' P') m'
          (jetMap φ N' x' w0') (jetMap φ N' x' u0') k).eqSymm

theorem jet_map_polyNewtonRoot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w0 u0 s : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyNewtonRoot q₁ F₁ R₁ S₁ N G d P m w0 u0 s) ≐
      polyNewtonRoot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0) s :=
  (hrl_jet_map_polyNewtonPair φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w0 u0 s
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN).andE₁

theorem jet_map_polyNewtonInv [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w0 u0 s : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) (hmN : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyNewtonInv q₁ F₁ R₁ S₁ N G d P m w0 u0 s) ≐
      polyNewtonInv q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x P) m (jetMap φ N x w0) (jetMap φ N x u0) s :=
  (hrl_jet_map_polyNewtonPair φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P m w0 u0 s
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG hmN).andE₂

private theorem hrl_poly_newtonNextRoot_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyNewtonNextRoot q F R S N G d P m
        (polyMod q F R S N G d w) (polyMod q F R S N G d u) ≐
      polyNewtonNextRoot q F R S N G d P m w u := by
  let B := polyModMul q F R S N G d u (polyCompMod q F R S N G d P w m)
  have hB_red := poly_modMul_red q F R S N G d u (polyCompMod q F R S N G d P w m) hq hF hR hG
  have hBeq : Γ ⊢[PRAAx] polyModMul q F R S N G d (polyMod q F R S N G d u)
      (polyCompMod q F R S N G d P (polyMod q F R S N G d w) m) ≐ B :=
    (poly_modMul_mod_left q F R S N G d u _ hq hF hR hG).eqTrans
      (poly_modMul_congr q F R S N G d (.eqRefl u) (poly_compMod_mod_arg q F R S N G d P w m hq hF hR hG))
  unfold polyNewtonNextRoot
  refine (poly_mod_congr q F R S N G d (poly_sub_congr q F N (.eqRefl _) hBeq)).eqTrans ?_
  refine (poly_mod_sub q F R S N G d (polyMod q F R S N G d w) B hq hF hR hG hB_red).eqTrans ?_
  refine (poly_sub_congr q F N (poly_mod_idemp q F R S N G d w hq hF hR hG) (.eqRefl _)).eqTrans ?_
  exact (poly_mod_sub q F R S N G d w B hq hF hR hG hB_red).eqSymm

private theorem hrl_poly_newtonNextInv_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyNewtonNextInv q F R S N G d P m
        (polyMod q F R S N G d w) (polyMod q F R S N G d u) ≐
      polyNewtonNextInv q F R S N G d P m w u := by
  let P' := polyDeriv q F N P
  let w_m := polyNewtonNextRoot q F R S N G d P m (polyMod q F R S N G d w) (polyMod q F R S N G d u)
  let w' := polyNewtonNextRoot q F R S N G d P m w u
  have hw_eq := hrl_poly_newtonNextRoot_mod_arg q F R S N G d P m w u hq hF hR hG
  unfold polyNewtonNextInv
  refine (poly_modMul_mod_left q F R S N G d u _ hq hF hR hG).eqTrans ?_
  refine poly_modMul_congr q F R S N G d (.eqRefl u) ?_
  refine poly_sub_congr q F N (.eqRefl _) ?_
  exact (poly_modMul_mod_right q F R S N G d _ u hq hF hR hG).eqTrans
    (poly_modMul_congr q F R S N G d
      (poly_compMod_congr q F R S N G d (.eqRefl P') hw_eq (.eqRefl _)) (.eqRefl u))

theorem poly_newtonNextRoot_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyNewtonNextRoot q F R S N Pmod dP P m w u) ≐
      polyNewtonNextRoot q F R S N G dG P m w u := by
  let B := polyModMul q F R S N Pmod dP u (polyCompMod q F R S N Pmod dP P w m)
  let BG := polyModMul q F R S N G dG u (polyCompMod q F R S N G dG P w m)
  have hB_red := poly_modMul_red q F R S N Pmod dP u (polyCompMod q F R S N Pmod dP P w m) hq hF hR hP
  have hBG_red := poly_modMul_red q F R S N G dG u (polyCompMod q F R S N G dG P w m) hq hF hR hG
  have hBG_eq : Γ ⊢[PRAAx] polyMod q F R S N G dG B ≐ BG :=
    (poly_modMul_of_mul_factor q F R S N Pmod G H dP dG dH _ _ hq hF hR hP hG hH hdeg hfac h2P).eqTrans
      ((poly_modMul_mod_right q F R S N G dG u _ hq hF hR hG).eqSymm.eqTrans
        (poly_modMul_congr q F R S N G dG (.eqRefl u)
          (poly_compMod_of_mul_factor q F R S N Pmod G H dP dG dH P w m
            hq hF hR hP hG hH hdeg hfac h2P)))
  refine (poly_mod_of_mul_factor q F R S N Pmod G H dP dG dH _
    hq hF hR hP hG hH hdeg hfac).eqTrans ?_
  refine (poly_mod_sub q F R S N G dG w B hq hF hR hG hB_red).eqTrans ?_
  refine (poly_sub_congr q F N (.eqRefl _)
    (hBG_eq.eqTrans (poly_mod_eq_self_of_trunc q F R S N G dG BG hq hF hR hG
      (poly_modMul_trunc q F R S N G dG u _ hq hF hR hG)).eqSymm)).eqTrans ?_
  exact (poly_mod_sub q F R S N G dG w BG hq hF hR hG hBG_red).eqSymm

theorem poly_newtonNextInv_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH P m w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyNewtonNextInv q F R S N Pmod dP P m w u) ≐
      polyNewtonNextInv q F R S N G dG P m w u := by
  let P' := polyDeriv q F N P
  let wP := polyNewtonNextRoot q F R S N Pmod dP P m w u
  let wG := polyNewtonNextRoot q F R S N G dG P m w u
  let T := jetScale q F N two (jetUnit q F R S N)
  let BP := polyModMul q F R S N Pmod dP (polyCompMod q F R S N Pmod dP P' wP (monus m one)) u
  let BG := polyModMul q F R S N G dG (polyCompMod q F R S N G dG P' wG (monus m one)) u
  have hBP_red := poly_modMul_red q F R S N Pmod dP
    (polyCompMod q F R S N Pmod dP P' wP (monus m one)) u hq hF hR hP
  have hBG_red := poly_modMul_red q F R S N G dG
    (polyCompMod q F R S N G dG P' wG (monus m one)) u hq hF hR hG
  have hw_proj := poly_newtonNextRoot_of_mul_factor q F R S N Pmod G H dP dG dH P m w u
    hq hF hR hP hG hH hdeg hfac h2P
  have hBG_eq : Γ ⊢[PRAAx] polyMod q F R S N G dG BP ≐ BG :=
    (poly_modMul_of_mul_factor q F R S N Pmod G H dP dG dH _ u hq hF hR hP hG hH hdeg hfac h2P).eqTrans
      ((poly_modMul_mod_left q F R S N G dG _ u hq hF hR hG).eqSymm.eqTrans
        (poly_modMul_congr q F R S N G dG
          ((poly_compMod_of_mul_factor q F R S N Pmod G H dP dG dH P' wP (monus m one)
            hq hF hR hP hG hH hdeg hfac h2P).eqTrans
            ((poly_compMod_mod_arg q F R S N G dG P' wP (monus m one) hq hF hR hG).eqSymm.eqTrans
              (poly_compMod_congr q F R S N G dG (.eqRefl P') hw_proj (.eqRefl _))))
          (.eqRefl u)))
  refine (poly_modMul_of_mul_factor q F R S N Pmod G H dP dG dH u _
    hq hF hR hP hG hH hdeg hfac h2P).eqTrans ?_
  refine (poly_modMul_mod_right q F R S N G dG u _ hq hF hR hG).eqSymm.eqTrans ?_
  refine (poly_modMul_congr q F R S N G dG (.eqRefl u) ?_).eqTrans
    (poly_modMul_mod_right q F R S N G dG u (polySub q F N T BG) hq hF hR hG)
  refine (poly_mod_sub q F R S N G dG T BP hq hF hR hG hBP_red).eqTrans ?_
  refine (poly_sub_congr q F N (.eqRefl _)
    (hBG_eq.eqTrans (poly_mod_eq_self_of_trunc q F R S N G dG BG hq hF hR hG
      (poly_modMul_trunc q F R S N G dG _ u hq hF hR hG)).eqSymm)).eqTrans ?_
  exact (poly_mod_sub q F R S N G dG T BG hq hF hR hG hBG_red).eqSymm

private theorem hrl_poly_newtonPair_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH P m w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx]
      polyMod q F R S N G dG (polyNewtonRoot q F R S N Pmod dP P m w0 u0 s) ≐
        polyNewtonRoot q F R S N G dG P m (polyMod q F R S N G dG w0) (polyMod q F R S N G dG u0) s ⋏
      polyMod q F R S N G dG (polyNewtonInv q F R S N Pmod dP P m w0 u0 s) ≐
        polyNewtonInv q F R S N G dG P m (polyMod q F R S N G dG w0) (polyMod q F R S N G dG u0) s := by
  ipra_induct s using [subst_polyMod, subst_polyNewtonRoot, subst_polyNewtonInv]
  · exact .andI
      ((poly_mod_congr q F R S N G dG (poly_newtonRoot_zero q F R S N Pmod dP P m w0 u0)).eqTrans
        (poly_newtonRoot_zero q F R S N G dG P m _ _).eqSymm)
      ((poly_mod_congr q F R S N G dG (poly_newtonInv_zero q F R S N Pmod dP P m w0 u0)).eqTrans
        (poly_newtonInv_zero q F R S N G dG P m _ _).eqSymm)
  · ipra_step [ih] with [hq, hF, hR, hP, hG, hH, hdeg, hfac, h2P] using
      [subst_polyMod, subst_polyNewtonRoot, subst_polyNewtonInv]
    ipra_scope k sh Δ shifting [q, F, R, S, N, Pmod, G, H, dP, dG, dH, P, m, w0, u0]
    let wP := polyNewtonRoot q' F' R' S' N' Pmod' dP' P' m' w0' u0' k
    let uP := polyNewtonInv q' F' R' S' N' Pmod' dP' P' m' w0' u0' k
    refine .andI ?_ ?_
    · refine (poly_mod_congr q' F' R' S' N' G' dG'
        (poly_newtonRoot_succ q' F' R' S' N' Pmod' dP' P' m' w0' u0' k)).eqTrans ?_
      refine (poly_newtonNextRoot_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' P' m' wP uP
        hq hF hR hP hG hH hdeg hfac h2P).eqTrans ?_
      refine (hrl_poly_newtonNextRoot_mod_arg q' F' R' S' N' G' dG' P' m' wP uP hq hF hR hG).eqSymm.eqTrans ?_
      exact (poly_newtonNextRoot_congr q' F' R' S' N' G' dG' P' m' ih.andE₁ ih.andE₂).eqTrans
        (poly_newtonRoot_succ q' F' R' S' N' G' dG' P' m' _ _ k).eqSymm
    · refine (poly_mod_congr q' F' R' S' N' G' dG'
        (poly_newtonInv_succ q' F' R' S' N' Pmod' dP' P' m' w0' u0' k)).eqTrans ?_
      refine (poly_newtonNextInv_of_mul_factor q' F' R' S' N' Pmod' G' H' dP' dG' dH' P' m' wP uP
        hq hF hR hP hG hH hdeg hfac h2P).eqTrans ?_
      refine (hrl_poly_newtonNextInv_mod_arg q' F' R' S' N' G' dG' P' m' wP uP hq hF hR hG).eqSymm.eqTrans ?_
      exact (poly_newtonNextInv_congr q' F' R' S' N' G' dG' P' m' ih.andE₁ ih.andE₂).eqTrans
        (poly_newtonInv_succ q' F' R' S' N' G' dG' P' m' _ _ k).eqSymm

theorem poly_newtonRoot_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH P m w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyNewtonRoot q F R S N Pmod dP P m w0 u0 s) ≐
      polyNewtonRoot q F R S N G dG P m (polyMod q F R S N G dG w0) (polyMod q F R S N G dG u0) s :=
  (hrl_poly_newtonPair_of_mul_factor q F R S N Pmod G H dP dG dH P m w0 u0 s
    hq hF hR hP hG hH hdeg hfac h2P).andE₁

theorem poly_newtonInv_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N Pmod G H dP dG dH P m w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N Pmod dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] Pmod ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyNewtonInv q F R S N Pmod dP P m w0 u0 s) ≐
      polyNewtonInv q F R S N G dG P m (polyMod q F R S N G dG w0) (polyMod q F R S N G dG u0) s :=
  (hrl_poly_newtonPair_of_mul_factor q F R S N Pmod G H dP dG dH P m w0 u0 s
    hq hF hR hP hG hH hdeg hfac h2P).andE₂

/-- Evaluating a polynomial root `(W, U)` in `(R[T]/(T^N))/(G)` at any root `X` of `G` produces an exact scalar root `(Y, V)` of `P`. -/
theorem poly_eval_hensel_root_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d P m W U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hN : Γ ⊢[PRAAx] lt zero N)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d ≐ U)
    (hfW : Γ ⊢[PRAAx] polyCompMod q F R S N G d P W m ≐ jetZero q F N)
    (hinvW : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐ jetUnit q F R S N)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    let Y := towerEval q F R S X N W
    let V := towerEval q F R S X N U
    Γ ⊢[PRAAx] towerEval q F R S Y m P ≐ coeffZero q F ⋏
      coeffMul q F R S (towerEval q F R S Y (monus m one) (polyDeriv q F N P)) V ≐ coeffUnit q F R S := by
  intro Y V
  have pos := le_trans Common.one_le_two hq
  let P' := polyDeriv q F N P
  let D := polyCompMod q F R S N G d P' W (monus m one)
  have hW_red := poly_red_of_trunc q F N W d pos hW
  have hU_red := poly_red_of_trunc q F N U d pos hU
  have hD_red := poly_compMod_red q F R S N G d P' W (monus m one) hq hF hR hG
  have hP_eval : Γ ⊢[PRAAx] towerEval q F R S Y m P ≐ coeffZero q F :=
    (poly_eval_compMod_of_root q F R S X N G d P W m hq hF hR hG hd h2d hW_red hroot).eqSymm.eqTrans
      ((tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hfW).eqTrans
        (poly_eval_zero q F R S X N hq hF hR))
  have hD_eval : Γ ⊢[PRAAx] towerEval q F R S X N D ≐ towerEval q F R S Y (monus m one) P' :=
    poly_eval_compMod_of_root q F R S X N G d P' W (monus m one) hq hF hR hG hd h2d hW_red hroot
  have hinv_eval : Γ ⊢[PRAAx] coeffMul q F R S (towerEval q F R S Y (monus m one) P') V ≐
      coeffUnit q F R S :=
    (mul_pair_congr q F R S hD_eval.eqSymm (.eqRefl V)).eqTrans
      ((poly_eval_modMul_of_root q F R S X N G d D U hq hF hR hG h2d hD_red hU_red hroot).eqSymm.eqTrans
        ((tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hinvW).eqTrans
          (poly_eval_unit q F R S X N hq hF hR hN)))
  exact .andI hP_eval hinv_eval

theorem poly_modPow_scale_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetScale q F N a (jetUnit q F R S N)) k ≐
      jetScale q F N (pw a k) (jetUnit q F R S N) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_polyModPow, subst_jetScale, subst_jetUnit, pw]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    exact (hrl_unit_red q F R S N hq hF hR).eqSymm.eqTrans
      (jet_scale_congr q F N (pw_zero a).eqSymm (.eqRefl (jetUnit q F R S N)))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd] using
      [subst_polyModPow, subst_jetScale, subst_jetUnit, pw]
    ipra_scope m sh Δ shifting [q, F, R, S, N, G, d, a]
    let U := jetUnit q' F' R' S' N'
    refine (poly_modPow_succ q' F' R' S' N' G' d' _ m).eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans ?_
    refine (hrl_modMul_scale_left q' F' R' S' N' G' d' (pw a' m) U _ hq hF hR hG).eqTrans ?_
    refine (jet_scale_congr q' F' N' (.eqRefl (pw a' m))
      ((poly_modMul_comm q' F' R' S' N' G' d' U _ hq hF).eqTrans
        ((hrl_modMul_scale_left q' F' R' S' N' G' d' a' U U hq hF hR hG).eqTrans
          (jet_scale_congr q' F' N' (.eqRefl a')
            ((poly_modMul_unit_left q' F' R' S' N' G' d' U hq hF hR hG hd).eqTrans
              (poly_mod_unit q' F' R' S' N' G' d' hq hF hR hG hd)))))).eqTrans ?_
    exact (hrl_scale_mul q' F' N' (pw a' m) a' U pos).eqTrans
      (jet_scale_congr q' F' N' (pw_succ a' m).eqSymm (.eqRefl U))

omit [Coefficients] in
private theorem hrl_le_succ_left_of_add2 (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (heq : Γ ⊢[PRAAx] c ≐ a + a + b) :
    Γ ⊢[PRAAx] le (succ a) c := by ipra_le! with [ha, heq]

omit [Coefficients] in
private theorem hrl_mul_add2_right (a x y : PTm n) (h : Γ ⊢[PRAAx] x ≐ succ (succ y)) :
    Γ ⊢[PRAAx] a * x ≐ a + a + a * y :=
  (congrMul (.eqRefl a) h).eqTrans (by ipra_ring)

private theorem hrl_modPow_power_succ_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d H dH t k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H dH)
    (hdH : Γ ⊢[PRAAx] le one dH) (h2d : Γ ⊢[PRAAx] le (d + d) N)
    (hd_eq : Γ ⊢[PRAAx] d ≐ dH * t)
    (hle : Γ ⊢[PRAAx] le (succ (succ k)) t)
    (ih : Γ ⊢[PRAAx] le (succ k) t ⟶ polyModPow q F R S N G d H k ≐ jetPower q F R S N H k) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d H (succ k) ≐ jetPower q F R S N H (succ k) := by
  have pos := le_trans Common.one_le_two hq
  have hle_prev : Γ ⊢[PRAAx] le (succ k) t := by ipra_le! with [hle]
  have hk_eq : Γ ⊢[PRAAx] polyModPow q F R S N G d H k ≐ jetPower q F R S N H k :=
    ih.impE hle_prev
  have hpow_step : Γ ⊢[PRAAx] polyModPow q F R S N G d H (succ k) ≐
      polyModMul q F R S N G d (jetPower q F R S N H k) H :=
    (poly_modPow_succ q F R S N G d H k).eqTrans
      (poly_modMul_congr q F R S N G d hk_eq (.eqRefl H))
  have hA_succ : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N H k) (succ (dH * k)) ≐
      jetPower q F R S N H k :=
    poly_trunc_power_succ q F R S N H dH k hq hF hR hH.andE₂.andE₁
  have hs1 : Γ ⊢[PRAAx] t ≐ succ k + monus t (succ k) := eq_add_of_le hle_prev
  have hmul1 : Γ ⊢[PRAAx] d ≐ dH * k + dH + dH * monus t (succ k) :=
    hd_eq.eqTrans ((congrMul (.eqRefl dH) hs1).eqTrans (by ipra_ring))
  have hleA : Γ ⊢[PRAAx] le (succ (dH * k)) d := by ipra_le! with [hdH, hmul1]
  have hA_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N H k) (d + zero) ≐
      jetPower q F R S N H k :=
    (poly_trunc_congr q F N (.eqRefl _) (add_zero d)).eqTrans
      (poly_trunc_mono q F N _ (succ (dH * k)) d pos hA_succ hleA)
  have hs2 : Γ ⊢[PRAAx] t ≐ succ (succ k) + monus t (succ (succ k)) := eq_add_of_le hle
  have hmul2 : Γ ⊢[PRAAx] d ≐ dH * succ k + dH + dH * monus t (succ (succ k)) :=
    hd_eq.eqTrans ((congrMul (.eqRefl dH) hs2).eqTrans (by ipra_ring))
  have hmulH : Γ ⊢[PRAAx] d ≐ dH + dH + (dH * k + dH * monus t (succ (succ k))) :=
    hmul2.eqTrans (by ipra_ring)
  have hleH : Γ ⊢[PRAAx] le (succ dH) d := by ipra_le! with [hdH, hmulH]
  have hleC : Γ ⊢[PRAAx] le (succ (dH * succ k)) d := by ipra_le! with [hdH, hmul2]
  have hB_tr : Γ ⊢[PRAAx] polyTrunc q F N H (d + zero) ≐ H :=
    (poly_trunc_congr q F N (.eqRefl _) (add_zero d)).eqTrans
      (poly_trunc_mono q F N H (succ dH) d pos hH.andE₂.andE₁ hleH)
  have hC_succ : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N H (succ k)) (succ (dH * succ k)) ≐
      jetPower q F R S N H (succ k) :=
    poly_trunc_power_succ q F R S N H dH (succ k) hq hF hR hH.andE₂.andE₁
  have hC_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N H (succ k)) d ≐
      jetPower q F R S N H (succ k) :=
    poly_trunc_mono q F N _ (succ (dH * succ k)) d pos hC_succ hleC
  have hdeg : Γ ⊢[PRAAx] le ((d + zero) + (d + zero)) N := by ipra_le! with [h2d]
  have hmul_eq := poly_mod_mul_eq_modMul q F R S N G d (jetPower q F R S N H k) H zero zero
    hq hF hR hG hA_tr hB_tr hdeg
  exact hpow_step.eqTrans (hmul_eq.eqSymm.eqTrans
    ((poly_mod_congr q F R S N G d (jet_power_succ q F R S N H k).eqSymm).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hC_tr)))

private theorem hrl_modPow_power_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d H dH t k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H dH)
    (hd1 : Γ ⊢[PRAAx] le one d) (hdH : Γ ⊢[PRAAx] le one dH)
    (h2d : Γ ⊢[PRAAx] le (d + d) N)
    (hd_eq : Γ ⊢[PRAAx] d ≐ dH * t) :
    Γ ⊢[PRAAx] le (succ k) t ⟶
      polyModPow q F R S N G d H k ≐ jetPower q F R S N H k := by
  ipra_induct k using [subst_polyModPow, subst_jetPower]
  · ipra_enter [_h0] with [hq, hF, hR, hG, hd1] using [subst_polyModPow, subst_jetPower]
    exact (poly_modPow_zero_of_one q F R S N G d H hq hF hR hG hd1).eqTrans
      (jet_power_zero q F R S N H).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hH, hdH, h2d, hd_eq] using [subst_polyModPow, subst_jetPower]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, H, dH, t]
    ipra_enter [hle] with [ih, hq, hF, hR, hG, hH, hdH, h2d, hd_eq] using [subst_polyModPow, subst_jetPower]
    exact hrl_modPow_power_succ_step q' F' R' S' N' G' d' H' dH' t' k'
      hq hF hR hG hH hdH h2d hd_eq hle ih

private theorem hrl_modPow_mod_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyMod q F R S N G d A) m ≐
      polyModPow q F R S N G d A m := by
  ipra_induct m using [subst_polyModPow, subst_polyMod]
  · exact (poly_modPow_zero q F R S N G d (polyMod q F R S N G d A)).eqTrans
      (poly_modPow_zero q F R S N G d A).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG] using [subst_polyModPow, subst_polyMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A]
    refine (poly_modPow_succ q' F' R' S' N' G' d' (polyMod q' F' R' S' N' G' d' A') m').eqTrans ?_
    refine .eqTrans ?_ (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqSymm
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans ?_
    exact poly_mod_congr q' F' R' S' N' G' d'
      (jet_mul_congr q' F' R' S' N' (.eqRefl _) (poly_mod_idemp q' F' R' S' N' G' d' A' hq hF hR hG))

private theorem hrl_modMul_mod_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyMod q F R S N G d A) B ≐
      polyModMul q F R S N G d A B :=
  poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_idemp q F R S N G d A hq hF hR hG) (.eqRefl _))

/-- Modulo `H^t` (of degree `d = dH * t` with `1 ≤ t` and `2 * d ≤ N`), `H^t ≡ 0`. -/
theorem poly_modPow_power_self_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N H dH t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H dH) (hdH : Γ ⊢[PRAAx] le one dH)
    (ht : Γ ⊢[PRAAx] le one t)
    (h2 : Γ ⊢[PRAAx] le (two * (dH * t)) N) :
    let G := jetPower q F R S N H t
    let d := dH * t
    Γ ⊢[PRAAx] polyModPow q F R S N G d H t ≐ jetZero q F N := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  have ts : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le ht
  have htmul : Γ ⊢[PRAAx] dH * t ≐ dH + dH * pred t := by
    have ht' : Γ ⊢[PRAAx] dH * t ≐ dH * succ (pred t) := congrMul (.eqRefl dH) ts
    exact ht'.eqTrans (by ipra_ring)
  have hd1 : Γ ⊢[PRAAx] le one (dH * t) := by ipra_le! with [hdH, htmul]
  have h2eq : Γ ⊢[PRAAx] two * (dH * t) ≐ dH * t + dH * t := by ipra_ring
  have h2d : Γ ⊢[PRAAx] le (dH * t + dH * t) N := le_congr h2eq (.eqRefl N) h2
  have hN : Γ ⊢[PRAAx] lt zero N := by ipra_le! with [hd1, h2d]
  have hdltN : Γ ⊢[PRAAx] lt (dH * t) N := by ipra_le! with [hd1, h2d]
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N (jetPower q F R S N H t) (dH * t) :=
    poly_monic_power q F R S N H dH t hq hF hR hN hH hdltN
  have hstep := hrl_modPow_power_step q F R S N (jetPower q F R S N H t) (dH * t)
    H dH t (pred t) hq hF hR hG hH hd1 hdH h2d (.eqRefl (dH * t))
  have hpt_le : Γ ⊢[PRAAx] le (succ (pred t)) t :=
    le_congr ts (.eqRefl t) (le_refl t)
  have hprev := hstep.impE hpt_le
  have hpow_t : Γ ⊢[PRAAx] polyModPow q F R S N (jetPower q F R S N H t) (dH * t) H t ≐
      polyModMul q F R S N (jetPower q F R S N H t) (dH * t)
        (jetPower q F R S N H (pred t)) H :=
    (poly_modPow_congr q F R S N (jetPower q F R S N H t) (dH * t) (.eqRefl H) ts).eqTrans
      ((poly_modPow_succ q F R S N (jetPower q F R S N H t) (dH * t) H (pred t)).eqTrans
        (poly_modMul_congr q F R S N (jetPower q F R S N H t) (dH * t) hprev (.eqRefl H)))
  have hA_succ := poly_trunc_power_succ q F R S N H dH (pred t) hq hF hR hH.andE₂.andE₁
  have hleA : Γ ⊢[PRAAx] le (succ (dH * pred t)) (dH * t) := by ipra_le! with [hdH, htmul]
  have hA_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N H (pred t)) (dH * t + zero) ≐
      jetPower q F R S N H (pred t) :=
    (poly_trunc_congr q F N (.eqRefl _) (add_zero (dH * t))).eqTrans
      (poly_trunc_mono q F N _ (succ (dH * pred t)) (dH * t) pos hA_succ hleA)
  have hdeg : Γ ⊢[PRAAx] le ((dH * t + zero) + (dH * t + zero)) N := by ipra_le! with [h2d]
  ipra_cases (zero_or_succ (pred t)) as [hpz, hps] with
      [ts, hd1, hG, pos, hq, hF, hR, hH, hdH, hpow_t, hA_tr, hdeg]
  · have ht1 := ts.eqTrans (congrSucc hpz)
    have hH_red := poly_red_of_trunc q F N H (succ dH) pos hH.andE₂.andE₁
    have hG_eq := (poly_power_congr q F R S N (.eqRefl H) ht1).eqTrans
      ((jet_power_succ q F R S N H zero).eqTrans
        ((jet_mul_congr q F R S N (jet_power_zero q F R S N H) (.eqRefl H)).eqTrans
          (poly_unit_mul_of_red q F R S N H hq hF hR hH_red)))
    exact (poly_modPow_congr q F R S N (jetPower q F R S N H t) (dH * t) (.eqRefl H) ht1).eqTrans
      ((poly_modPow_one q F R S N (jetPower q F R S N H t) (dH * t) H hq hF hR hG hd1).eqTrans
        ((poly_mod_congr q F R S N (jetPower q F R S N H t) (dH * t) hG_eq.eqSymm).eqTrans
          (poly_mod_self q F R S N (jetPower q F R S N H t) (dH * t) hq hF hR hG)))
  · have hts2 := ts.eqTrans (congrSucc hps)
    have hmulH := hrl_mul_add2_right dH t (pred (pred t)) hts2
    have hleH := hrl_le_succ_left_of_add2 dH (dH * pred (pred t)) (dH * t) hdH hmulH
    have hH_tr := (poly_trunc_congr q F N (.eqRefl H) (add_zero (dH * t))).eqTrans
      (poly_trunc_mono q F N H (succ dH) (dH * t) pos hH.andE₂.andE₁ hleH)
    have hmul_eq := poly_mod_mul_eq_modMul q F R S N (jetPower q F R S N H t) (dH * t)
      (jetPower q F R S N H (pred t)) H zero zero hq hF hR hG hA_tr hH_tr hdeg
    exact hpow_t.eqTrans (hmul_eq.eqSymm.eqTrans
      ((poly_mod_congr q F R S N (jetPower q F R S N H t) (dH * t)
        ((jet_power_succ q F R S N H (pred t)).eqSymm.eqTrans
          (poly_power_congr q F R S N (.eqRefl H) ts.eqSymm))).eqTrans
        (poly_mod_self q F R S N (jetPower q F R S N H t) (dH * t) hq hF hR hG)))

/-- Constructive `H`-adic Hensel root lifting modulo `(H^t, T^N)` when `2 * (dH * t) ≤ N`. -/
theorem poly_hensel_lift_mod_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N H dH t P m w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H dH) (hdH : Γ ⊢[PRAAx] le one dH)
    (ht : Γ ⊢[PRAAx] le one t)
    (h2 : Γ ⊢[PRAAx] le (two * (dH * t)) N)
    (hm : Γ ⊢[PRAAx] le m N)
    (hw0 : Γ ⊢[PRAAx] polyTrunc q F N w0 (dH * t) ≐ w0)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 (dH * t) ≐ u0)
    (hf0 : Γ ⊢[PRAAx] polyCompMod q F R S N (jetPower q F R S N H t) (dH * t) P w0 m ≐
      polyModMul q F R S N (jetPower q F R S N H t) (dH * t) H a0)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N (jetPower q F R S N H t) (dH * t)
        (polyCompMod q F R S N (jetPower q F R S N H t) (dH * t)
          (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N (jetPower q F R S N H t) (dH * t) H b0) :
    let G := jetPower q F R S N H t
    let d := dH * t
    let W := polyNewtonRoot q F R S N G d P m w0 u0 t
    let U := polyNewtonInv q F R S N G d P m w0 u0 t
    let C := polyNewtonWitC q F R S N G d P m H w0 u0 a0 b0 t
    Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W ⋏
      polyTrunc q F N U d ≐ U ⋏
      polyCompMod q F R S N G d P W m ≐ jetZero q F N ⋏
      polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐
        jetUnit q F R S N ⋏
      W ≐ jetAdd q F N w0 (polyModMul q F R S N G d H C) := by
  intro G d W U C
  have pos := le_trans Common.one_le_two hq
  have ts : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le ht
  have htmul : Γ ⊢[PRAAx] d ≐ dH + dH * pred t := by
    have ht' : Γ ⊢[PRAAx] dH * t ≐ dH * succ (pred t) := congrMul (.eqRefl dH) ts
    exact ht'.eqTrans (by ipra_ring)
  have hd1 : Γ ⊢[PRAAx] le one d := by ipra_le! with [hdH, htmul]
  have h2eq : Γ ⊢[PRAAx] two * d ≐ d + d := by ipra_ring
  have h2d : Γ ⊢[PRAAx] le (d + d) N := le_congr h2eq (.eqRefl N) h2
  have hN : Γ ⊢[PRAAx] lt zero N := by ipra_le! with [hd1, h2d]
  have hdltN : Γ ⊢[PRAAx] lt d N := by ipra_le! with [hd1, h2d]
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_monic_power q F R S N H dH t hq hF hR hN hH hdltN
  let Z := polyMod q F R S N G d H
  have hzK : Γ ⊢[PRAAx] polyModPow q F R S N G d Z t ≐ jetZero q F N :=
    (hrl_modPow_mod_left q F R S N G d H t hq hF hR hG).eqTrans
      (poly_modPow_power_self_zero q F R S N H dH t hq hF hR hH hdH ht h2)
  have hf0' : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w0 m ≐
      polyModMul q F R S N G d Z a0 :=
    hf0.eqTrans (hrl_modMul_mod_left q F R S N G d H a0 hq hF hR hG).eqSymm
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N G d Z b0 :=
    hinv0.eqTrans (hrl_modMul_mod_left q F R S N G d H b0 hq hF hR hG).eqSymm
  have hmain := poly_hensel_exact_root q F R S N G d P m Z t w0 u0 a0 b0
    hq hF hR hG hd1 h2 hm hzK hw0 hu0 hf0' hinv0'
  have hCZ : Γ ⊢[PRAAx] polyModMul q F R S N G d Z
      (polyNewtonWitC q F R S N G d P m Z w0 u0 a0 b0 t) ≐
      polyModMul q F R S N G d H C := by
    ipra_cases (zero_or_succ (pred t)) as [hpz, hps] with [ts, hG, pos, hq, hF, hR, hH, hdH]
    · have ht1 := ts.eqTrans (congrSucc hpz)
      have hH_red := poly_red_of_trunc q F N H (succ dH) pos hH.andE₂.andE₁
      have hG_eq := (poly_power_congr q F R S N (.eqRefl H) ht1).eqTrans
        ((jet_power_succ q F R S N H zero).eqTrans
          ((jet_mul_congr q F R S N (jet_power_zero q F R S N H) (.eqRefl H)).eqTrans
            (poly_unit_mul_of_red q F R S N H hq hF hR hH_red)))
      have hZ0 := (poly_mod_congr q F R S N G d hG_eq.eqSymm).eqTrans
        (poly_mod_self q F R S N G d hq hF hR hG)
      have hL : _ ⊢[PRAAx] polyModMul q F R S N G d Z
          (polyNewtonWitC q F R S N G d P m Z w0 u0 a0 b0 t) ≐ jetZero q F N :=
        (poly_modMul_congr q F R S N G d hZ0 (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)
      have hR' : _ ⊢[PRAAx] polyModMul q F R S N G d H C ≐ jetZero q F N :=
        (hrl_modMul_mod_left q F R S N G d H C hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_congr q F R S N G d hZ0 (.eqRefl C)).eqTrans
            (poly_modMul_zero_left q F R S N G d C hq hF hR hG))
      exact hL.eqTrans hR'.eqSymm
    · have hts2 := ts.eqTrans (congrSucc hps)
      have hmulH := hrl_mul_add2_right dH t (pred (pred t)) hts2
      have hleH := hrl_le_succ_left_of_add2 dH (dH * pred (pred t)) d hdH hmulH
      have hZH := poly_mod_eq_self_of_trunc q F R S N G d H hq hF hR hG
        (poly_trunc_mono q F N H (succ dH) d pos hH.andE₂.andE₁ hleH)
      exact poly_modMul_congr q F R S N G d hZH
        (by ipra_congr (polyNewtonWitC (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
              (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) : PTm 15)
            with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d,
              .eqRefl P, .eqRefl m, hZH, .eqRefl w0, .eqRefl u0, .eqRefl a0, .eqRefl b0, .eqRefl t])
  refine .andI hmain.andE₁ (.andI hmain.andE₂.andE₁ (.andI hmain.andE₂.andE₂.andE₂.andE₁
    (.andI hmain.andE₂.andE₂.andE₂.andE₂.andE₁ ?_)))
  exact hmain.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans (jet_add_congr q F N (.eqRefl w0) hCZ)

/-- Uniqueness of reduced Hensel lifts modulo `(H^t, T^N)` when `2 * (dH * t) ≤ N`. -/
theorem poly_hensel_unique_mod_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N H dH t P m w0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H dH) (hdH : Γ ⊢[PRAAx] le one dH)
    (ht : Γ ⊢[PRAAx] le one t)
    (h2 : Γ ⊢[PRAAx] le (two * (dH * t)) N)
    (hm : Γ ⊢[PRAAx] le m N)
    (hw0_red : Γ ⊢[PRAAx] polyTrunc q F N w0 (dH * t) ≐ w0)
    (hv : Γ ⊢[PRAAx] polyTrunc q F N v (dH * t) ≐ v)
    (hw : Γ ⊢[PRAAx] polyTrunc q F N w (dH * t) ≐ w)
    (hfv : Γ ⊢[PRAAx] polyCompMod q F R S N (jetPower q F R S N H t) (dH * t) P v m ≐ jetZero q F N)
    (hfw : Γ ⊢[PRAAx] polyCompMod q F R S N (jetPower q F R S N H t) (dH * t) P w m ≐ jetZero q F N)
    (hv0 : Γ ⊢[PRAAx] v ≐ jetAdd q F N w0
      (polyModMul q F R S N (jetPower q F R S N H t) (dH * t) H c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ jetAdd q F N w0
      (polyModMul q F R S N (jetPower q F R S N H t) (dH * t) H c2))
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N (jetPower q F R S N H t) (dH * t)
        (polyCompMod q F R S N (jetPower q F R S N H t) (dH * t)
          (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N (jetPower q F R S N H t) (dH * t) H b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  have ts : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le ht
  have htmul : Γ ⊢[PRAAx] dH * t ≐ dH + dH * pred t := by
    have ht' : Γ ⊢[PRAAx] dH * t ≐ dH * succ (pred t) := congrMul (.eqRefl dH) ts
    exact ht'.eqTrans (by ipra_ring)
  have hd1 : Γ ⊢[PRAAx] le one (dH * t) := by ipra_le! with [hdH, htmul]
  have h2eq : Γ ⊢[PRAAx] two * (dH * t) ≐ dH * t + dH * t := by ipra_ring
  have h2d : Γ ⊢[PRAAx] le (dH * t + dH * t) N := le_congr h2eq (.eqRefl N) h2
  have hN : Γ ⊢[PRAAx] lt zero N := by ipra_le! with [hd1, h2d]
  have hdltN : Γ ⊢[PRAAx] lt (dH * t) N := by ipra_le! with [hd1, h2d]
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N (jetPower q F R S N H t) (dH * t) :=
    poly_monic_power q F R S N H dH t hq hF hR hN hH hdltN
  let G := jetPower q F R S N H t
  let d := dH * t
  let Z := polyMod q F R S N G d H
  have hzK : Γ ⊢[PRAAx] polyModPow q F R S N G d Z t ≐ jetZero q F N :=
    (hrl_modPow_mod_left q F R S N G d H t hq hF hR hG).eqTrans
      (poly_modPow_power_self_zero q F R S N H dH t hq hF hR hH hdH ht h2)
  have hv0' : Γ ⊢[PRAAx] v ≐ jetAdd q F N w0 (polyModMul q F R S N G d Z c1) :=
    hv0.eqTrans (jet_add_congr q F N (.eqRefl w0)
      (hrl_modMul_mod_left q F R S N G d H c1 hq hF hR hG).eqSymm)
  have hw0' : Γ ⊢[PRAAx] w ≐ jetAdd q F N w0 (polyModMul q F R S N G d Z c2) :=
    hw0.eqTrans (jet_add_congr q F N (.eqRefl w0)
      (hrl_modMul_mod_left q F R S N G d H c2 hq hF hR hG).eqSymm)
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N G d Z b0 :=
    hinv0.eqTrans (hrl_modMul_mod_left q F R S N G d H b0 hq hF hR hG).eqSymm
  exact (poly_hensel_root_unique q F R S N G d P m Z t w0 u0 b0 c1 c2 v w
    hq hF hR hG hd1 h2 hm hzK (poly_red_of_trunc q F N w0 d pos hw0_red)
    hv hw hfv hfw hv0' hw0' hinv0').eqSymm

/-- Constructive `p`-adic Hensel root lifting in `(ℤ/p^kℤ)[T]/(G)` from a mod-`p` root `(w0, u0)`. -/
theorem poly_padic_hensel_root [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N G d P m w0 u0 a0 b0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hm : Γ ⊢[PRAAx] le m N)
    (hw0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N w0 d ≐ w0)
    (hu0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N u0 d ≐ u0)
    (hf0 : Γ ⊢[PRAAx] polyCompMod (pw p k) F R S N G d P w0 m ≐
      jetScale (pw p k) F N p a0)
    (hinv0 : Γ ⊢[PRAAx] polySub (pw p k) F N (jetUnit (pw p k) F R S N)
      (polyModMul (pw p k) F R S N G d
        (polyCompMod (pw p k) F R S N G d (polyDeriv (pw p k) F N P) w0 (monus m one)) u0) ≐
        jetScale (pw p k) F N p b0) :
    let q := pw p k
    let Z := jetScale q F N p (jetUnit q F R S N)
    let W := polyNewtonRoot q F R S N G d P m w0 u0 k
    let U := polyNewtonInv q F R S N G d P m w0 u0 k
    let C := polyNewtonWitC q F R S N G d P m Z w0 u0 a0 b0 k
    Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W ⋏
      polyTrunc q F N U d ≐ U ⋏
      polyCompMod q F R S N G d P W m ≐ jetZero q F N ⋏
      polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐
        jetUnit q F R S N ⋏
      W ≐ jetAdd q F N w0 (jetScale q F N p C) := by
  intro q Z W U C
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hzK : Γ ⊢[PRAAx] polyModPow q F R S N G d Z k ≐ jetZero q F N :=
    (poly_modPow_scale_unit q F R S N G d p k hq hF hR hG hd).eqTrans
      (hrl_scale_dvd q F N q (jetUnit q F R S N) pos
        (dvd_of_eq' (Common.pos_of_one_le pos) (Common.mul_one_right q).eqSymm))
  have hf0_tr := poly_compMod_trunc q F R S N G d P w0 m hq hF hR hG
  have hf0' : Γ ⊢[PRAAx] polyCompMod q F R S N G d P w0 m ≐
      polyModMul q F R S N G d Z a0 :=
    (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hf0_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hf0).eqTrans
        ((poly_mod_scale q F R S N G d p a0 hq hF hR hG).eqTrans
          ((jet_scale_congr q F N (.eqRefl p)
            (poly_modMul_unit_left q F R S N G d a0 hq hF hR hG hd).eqSymm).eqTrans
            (hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) a0 hq hF hR hG).eqSymm)))
  have hinv_tr : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0)) d ≐
      polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N G d
          (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) :=
    poly_trunc_sub q F N (jetUnit q F R S N) _ d pos
      (poly_trunc_unit q F R S N d hq hF hR hd)
      (poly_modMul_trunc q F R S N G d _ u0 hq hF hR hG)
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N G d Z b0 :=
    (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hinv_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hinv0).eqTrans
        ((poly_mod_scale q F R S N G d p b0 hq hF hR hG).eqTrans
          ((jet_scale_congr q F N (.eqRefl p)
            (poly_modMul_unit_left q F R S N G d b0 hq hF hR hG hd).eqSymm).eqTrans
            (hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) b0 hq hF hR hG).eqSymm)))
  have hmain := poly_hensel_exact_root q F R S N G d P m Z k w0 u0 a0 b0
    hq hF hR hG hd h2d hm hzK hw0 hu0 hf0' hinv0'
  have hC_mod : Γ ⊢[PRAAx] polyMod q F R S N G d C ≐ C :=
    poly_mod_eq_self_of_trunc q F R S N G d C hq hF hR hG hmain.andE₂.andE₂.andE₁
  refine .andI hmain.andE₁ (.andI hmain.andE₂.andE₁ (.andI hmain.andE₂.andE₂.andE₂.andE₁
    (.andI hmain.andE₂.andE₂.andE₂.andE₂.andE₁ ?_)))
  exact hmain.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans (jet_add_congr q F N (.eqRefl w0)
    ((hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) C hq hF hR hG).eqTrans
      (jet_scale_congr q F N (.eqRefl p)
        ((poly_modMul_unit_left q F R S N G d C hq hF hR hG hd).eqTrans hC_mod))))

/-- Uniqueness of reduced `p`-adic Hensel lifts in `(ℤ/p^kℤ)[T]/(G)` sharing `(w0, u0)` modulo `p`. -/
theorem poly_padic_hensel_root_unique [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N G d P m w0 u0 b0 c1 c2 v w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hm : Γ ⊢[PRAAx] le m N)
    (hw0_red : Γ ⊢[PRAAx] polyTrunc (pw p k) F N w0 d ≐ w0)
    (hv : Γ ⊢[PRAAx] polyTrunc (pw p k) F N v d ≐ v)
    (hw : Γ ⊢[PRAAx] polyTrunc (pw p k) F N w d ≐ w)
    (hfv : Γ ⊢[PRAAx] polyCompMod (pw p k) F R S N G d P v m ≐ jetZero (pw p k) F N)
    (hfw : Γ ⊢[PRAAx] polyCompMod (pw p k) F R S N G d P w m ≐ jetZero (pw p k) F N)
    (hv0 : Γ ⊢[PRAAx] v ≐ jetAdd (pw p k) F N w0 (jetScale (pw p k) F N p c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ jetAdd (pw p k) F N w0 (jetScale (pw p k) F N p c2))
    (hinv0 : Γ ⊢[PRAAx] polySub (pw p k) F N (jetUnit (pw p k) F R S N)
      (polyModMul (pw p k) F R S N G d
        (polyCompMod (pw p k) F R S N G d (polyDeriv (pw p k) F N P) w0 (monus m one)) u0) ≐
        jetScale (pw p k) F N p b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  let q := pw p k
  let Z := jetScale q F N p (jetUnit q F R S N)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hzK : Γ ⊢[PRAAx] polyModPow q F R S N G d Z k ≐ jetZero q F N :=
    (poly_modPow_scale_unit q F R S N G d p k hq hF hR hG hd).eqTrans
      (hrl_scale_dvd q F N q (jetUnit q F R S N) pos
        (dvd_of_eq' (Common.pos_of_one_le pos) (Common.mul_one_right q).eqSymm))
  have hv0' : Γ ⊢[PRAAx] v ≐ jetAdd q F N w0 (polyModMul q F R S N G d Z c1) :=
    (poly_mod_eq_self_of_trunc q F R S N G d v hq hF hR hG hv).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hv0).eqTrans
        ((poly_mod_add q F R S N G d w0 (jetScale q F N p c1) hq hF hR hG).eqTrans
          (jet_add_congr q F N
            (poly_mod_eq_self_of_trunc q F R S N G d w0 hq hF hR hG hw0_red)
            ((poly_mod_scale q F R S N G d p c1 hq hF hR hG).eqTrans
              ((jet_scale_congr q F N (.eqRefl p)
                (poly_modMul_unit_left q F R S N G d c1 hq hF hR hG hd).eqSymm).eqTrans
                (hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) c1 hq hF hR hG).eqSymm)))))
  have hw0' : Γ ⊢[PRAAx] w ≐ jetAdd q F N w0 (polyModMul q F R S N G d Z c2) :=
    (poly_mod_eq_self_of_trunc q F R S N G d w hq hF hR hG hw).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hw0).eqTrans
        ((poly_mod_add q F R S N G d w0 (jetScale q F N p c2) hq hF hR hG).eqTrans
          (jet_add_congr q F N
            (poly_mod_eq_self_of_trunc q F R S N G d w0 hq hF hR hG hw0_red)
            ((poly_mod_scale q F R S N G d p c2 hq hF hR hG).eqTrans
              ((jet_scale_congr q F N (.eqRefl p)
                (poly_modMul_unit_left q F R S N G d c2 hq hF hR hG hd).eqSymm).eqTrans
                (hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) c2 hq hF hR hG).eqSymm)))))
  have hinv_tr : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0)) d ≐
      polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N G d
          (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) :=
    poly_trunc_sub q F N (jetUnit q F R S N) _ d pos
      (poly_trunc_unit q F R S N d hq hF hR hd)
      (poly_modMul_trunc q F R S N G d _ u0 hq hF hR hG)
  have hinv0' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d
        (polyCompMod q F R S N G d (polyDeriv q F N P) w0 (monus m one)) u0) ≐
        polyModMul q F R S N G d Z b0 :=
    (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hinv_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hinv0).eqTrans
        ((poly_mod_scale q F R S N G d p b0 hq hF hR hG).eqTrans
          ((jet_scale_congr q F N (.eqRefl p)
            (poly_modMul_unit_left q F R S N G d b0 hq hF hR hG hd).eqSymm).eqTrans
            (hrl_modMul_scale_left q F R S N G d p (jetUnit q F R S N) b0 hq hF hR hG).eqSymm)))
  exact (poly_hensel_root_unique q F R S N G d P m Z k w0 u0 b0 c1 c2 v w
    hq hF hR hG hd h2d hm hzK (poly_red_of_trunc q F N w0 d pos hw0_red)
    hv hw hfv hfw hv0' hw0' hinv0').eqSymm

end LeanProofs.IPRA.Algebra.FiniteSeries

