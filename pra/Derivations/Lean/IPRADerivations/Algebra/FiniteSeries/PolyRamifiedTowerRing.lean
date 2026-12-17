import IPRADerivations.Algebra.FiniteSeries.PolyRamifiedTowerIso
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Constructive Ring Structure, Residue Exact Sequence & Hensel Lifting in Ramified Towers

Builds atop `PolyRamifiedTower` and `PolyRamifiedTowerIso` for the nilpotent ramified
extension $\mathcal{A} = (R[T]/(T^N)) / (f_0(T)^D - z \cdot U_0(T))$ over
$E = (R[T]/(T^N)) / (f_0(T))$ with zero `GRH` dependencies:

## Main Definitions & Theorems
- **Section 1 (Complete $E$-Module & Coordinate Multiplication)**:
  `polyTowerVecMulE`, `poly_towerEncode_mul_embed`, `poly_towerDecode_mul_embed`,
  `polyTowerVecMulX`, `poly_towerEncode_mul_X_const`, `poly_towerDecode_mul_X_const`,
  `polyTowerVecMulPowX`, `polyTowerVecMulLoop`, `polyTowerVecMul`,
  `poly_towerEncode_mul`, `poly_towerDecode_mul`, `poly_towerVecMul_comm`,
  `poly_towerVecMul_assoc`, `poly_towerVecMul_add_left`, `poly_towerVecMul_unit_left`.
- **Section 2 (Ramified Residue Ring Homomorphism & Exact Sequence)**:
  `polyRamifiedResProj`, `poly_ramifiedResProj_congr`, `poly_ramifiedResProj_trunc`,
  `poly_ramifiedResProj_zero`, `poly_ramifiedResProj_unit`, `poly_ramifiedResProj_add`,
  `poly_ramifiedResProj_sub`, `poly_ramifiedResProj_scale`, `poly_ramifiedResProj_act`,
  `poly_ramifiedResProj_mod`, `poly_ramifiedResProj_mul`, `poly_ramifiedResProj_pow`,
  `poly_ramifiedResProj_param_pow_ge`, `poly_ramifiedResProj_encode`,
  `poly_ramifiedResProj_decode`, `poly_ramifiedResProj_coords_of_eq`,
  `poly_ramifiedResProj_eq_of_coords`, `poly_ramifiedResProj_eq_iff_coords`,
  `poly_ramifiedResProj_eq_of_mul_pow`.
- **Section 3 (Ideal Nilpotence, Unit Lifting, Nakayama & Hensel Lift in $\mathcal{A}$)**:
  `polyRamifiedIdealWitness`, `poly_ramifiedIdealWitness_congr`,
  `poly_ramifiedIdealWitness_zero`, `poly_ramifiedIdealWitness_succ`,
  `poly_ramifiedIdealWitness_trunc`, `poly_ramified_ideal_pow_split`,
  `poly_ramified_ideal_pow_D`, `poly_ramified_ideal_nilpotent`,
  `polyRamifiedTailEncode`, `poly_ramifiedTailEncode_congr`,
  `poly_ramifiedTailEncode_zero`, `poly_ramifiedTailEncode_succ`,
  `poly_ramifiedTailEncode_trunc`, `poly_towerEncode_split_zero`,
  `poly_ramified_nilpotent_of_coord0`, `polyRamifiedUnitInv`,
  `poly_ramifiedUnitInv_trunc`, `poly_ramified_unit_lift`,
  `poly_ramified_unit_lift_of_coord0`, `poly_ramified_nakayama`,
  `polyRamifiedPrincipalQuot`, `poly_ramified_ideal_principal_of_unit`,
  `poly_ramified_hensel_lift_of_ideal`, `poly_ramified_hensel_unique_of_ideal`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Private Helpers -/

omit [Coefficients] in
private theorem prtr_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem prtr_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (prtr_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

omit [Coefficients] in
private theorem prtr_mul_le_self_left (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a * b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a * one ≐ a) (.eqRefl (a * b))
    (prtr_mul_le_mul_left a one b hb)

omit [Coefficients] in
private theorem prtr_le_two_mul_of_add_one (d c N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + c) N) :
    Γ ⊢[PRAAx] le (two * d) N :=
  le_trans (le_add_right (two * d) c) h

omit [Coefficients] in
private theorem prtr_lt_of_two_mul_add_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] (d + one) + d ≐ two * d + one)
    (le_add_right (d + one) d)) h

omit [Coefficients] in
private theorem prtr_le_two_mul_one_of_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (two * d + one) N :=
  le_trans (le_congr (.eqRefl (two * d + one))
    (by ipra_ring : Γ ⊢[PRAAx] (two * d + one) + a ≐ two * d + succ a)
    (le_add_right (two * d + one) a)) h

omit [Coefficients] in
private theorem prtr_le_succ_two_a_of_hN (a D N : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N) :
    Γ ⊢[PRAAx] le (succ (two * a)) N := by
  have haD : Γ ⊢[PRAAx] le a (a * D) := prtr_mul_le_self_left a D hD
  have h2a : Γ ⊢[PRAAx] le (two * a) (two * (a * D)) := prtr_mul_le_mul_left two a (a * D) haD
  have h1a : Γ ⊢[PRAAx] le one (succ a) := zero_lt_succ a
  have hsum : Γ ⊢[PRAAx] le (two * a + one) (two * (a * D) + succ a) :=
    Common.add_le_add h2a h1a
  exact le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * a + one ≐ succ (two * a))
    (.eqRefl (two * (a * D) + succ a)) hsum) hN

omit [Coefficients] in
private theorem prtr_le_two_mul_of_mono (a I D : PTm n) (hID : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] le (two * (a * I)) (two * (a * D)) :=
  prtr_mul_le_mul_left two (a * I) (a * D) (prtr_mul_le_mul_left a I D hID)

private theorem prtr_unit_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  jet_unit_one q F R S N hq hF hR

private theorem prtr_modMul_act_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetAct q F R S N z B) ≐
      jetAct q F R S N z (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (jetAct q F R S N z B) hq hF).eqTrans
    ((poly_modMul_act_left q F R S N G d z B A hq hF hR hG).eqTrans
      (jet_act_congr q F R S N (.eqRefl z) (poly_modMul_comm q F R S N G d B A hq hF)))

private theorem prtr_modPow_mul_exp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d P (m * t) ≐
      polyModPow q F R S N G d (polyModPow q F R S N G d P m) t := by
  ipra_induct t using [subst_polyModPow, PTm.subst_mul]
  · refine (poly_modPow_congr q F R S N G d (.eqRefl P) (mul_zero m)).eqTrans ?_
    exact (poly_modPow_zero q F R S N G d P).eqTrans
      (poly_modPow_zero q F R S N G d _).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d] using [subst_polyModPow, PTm.subst_mul]
    ipra_scope t' sh Δ shifting [q, F, R, S, N, G, d, P, m]
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl P') (mul_succ m' t')).eqTrans ?_
    refine (poly_modPow_add q' F' R' S' N' G' d' P' (m' * t') m' hq hF hR hG hd h2d).eqTrans ?_
    exact (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
      (poly_modPow_succ q' F' R' S' N' G' d' _ t').eqSymm

private theorem prtr_modPow_zero_ge [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hz : Γ ⊢[PRAAx] polyModPow q F R S N G d P m ≐ jetZero q F N)
    (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d P k ≐ jetZero q F N :=
  (poly_modPow_congr q F R S N G d (.eqRefl P) (prtr_add_monus m k hmk).eqSymm).eqTrans
    ((poly_modPow_add q F R S N G d P m (monus k m) hq hF hR hG hd h2d).eqTrans
      ((poly_modMul_congr q F R S N G d hz (.eqRefl _)).eqTrans
        (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)))

private theorem prtr_polyMod_eq_of_mod_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G1 G2 d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d)
    (hG_eq : Γ ⊢[PRAAx] G1 ≐ G2) :
    Γ ⊢[PRAAx] polyMod q F R S N G1 d A ≐ polyMod q F R S N G2 d A := by
  have sp := poly_mod_spec_raw q F R S N G2 d A hq hF hR hG2
  have hEq := sp.andE₂.andE₂.eqTrans
    (jet_add_congr q F N (jet_mul_congr q F R S N (.eqRefl _) hG_eq.eqSymm) (.eqRefl _))
  exact (poly_mod_unique q F R S N G1 _ _ d A hq hF hR hG1 sp.andE₁ sp.andE₂.andE₁ hEq).andE₂

private theorem prtr_polyModMul_eq_of_mod_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G1 G2 d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d)
    (hG_eq : Γ ⊢[PRAAx] G1 ≐ G2) :
    Γ ⊢[PRAAx] polyModMul q F R S N G1 d A B ≐ polyModMul q F R S N G2 d A B :=
  (prtr_polyMod_eq_of_mod_eq q F R S N G1 G2 d _ hq hF hR hG1 hG2 hG_eq).eqTrans
    (poly_mod_congr q F R S N G2 d
      (jet_mul_congr q F R S N
        (prtr_polyMod_eq_of_mod_eq q F R S N G1 G2 d A hq hF hR hG1 hG2 hG_eq)
        (prtr_polyMod_eq_of_mod_eq q F R S N G1 G2 d B hq hF hR hG1 hG2 hG_eq)))

private theorem prtr_polyModPow_eq_of_mod_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G1 G2 d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d)
    (hG_eq : Γ ⊢[PRAAx] G1 ≐ G2) :
    Γ ⊢[PRAAx] polyModPow q F R S N G1 d A m ≐ polyModPow q F R S N G2 d A m := by
  ipra_induct m using [subst_polyModPow]
  · exact (poly_modPow_zero q F R S N G1 d A).eqTrans
      ((prtr_polyMod_eq_of_mod_eq q F R S N G1 G2 d _ hq hF hR hG1 hG2 hG_eq).eqTrans
        (poly_modPow_zero q F R S N G2 d A).eqSymm)
  · ipra_step [ih] with [hq, hF, hR, hG1, hG2, hG_eq] using [subst_polyModPow]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G1, G2, d, A]
    exact (poly_modPow_succ q' F' R' S' N' G1' d' A' m').eqTrans
      ((prtr_polyModMul_eq_of_mod_eq q' F' R' S' N' G1' G2' d' _ A' hq hF hR hG1 hG2 hG_eq).eqTrans
        ((poly_modMul_congr q' F' R' S' N' G2' d' ih (.eqRefl A')).eqTrans
          (poly_modPow_succ q' F' R' S' N' G2' d' A' m').eqSymm))

private theorem prtr_polyCompMod_eq_of_mod_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G1 G2 d P A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d)
    (hG_eq : Γ ⊢[PRAAx] G1 ≐ G2) :
    Γ ⊢[PRAAx] polyCompMod q F R S N G1 d P A m ≐ polyCompMod q F R S N G2 d P A m := by
  ipra_induct m using [subst_polyCompMod]
  · exact (poly_compMod_zero q F R S N G1 d P A).eqTrans
      (poly_compMod_zero q F R S N G2 d P A).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG1, hG2, hG_eq] using [subst_polyCompMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G1, G2, d, P, A]
    exact (poly_compMod_succ q' F' R' S' N' G1' d' P' A' m').eqTrans
      ((prtr_polyMod_eq_of_mod_eq q' F' R' S' N' G1' G2' d' _ hq hF hR hG1 hG2 hG_eq).eqTrans
        ((poly_mod_congr q' F' R' S' N' G2' d'
          (jet_add_congr q' F' N' ih
            (jet_act_congr q' F' R' S' N' (.eqRefl _)
              (prtr_polyModPow_eq_of_mod_eq q' F' R' S' N' G1' G2' d' A' m' hq hF hR hG1 hG2 hG_eq)))).eqTrans
          (poly_compMod_succ q' F' R' S' N' G2' d' P' A' m').eqSymm))

private theorem prtr_jet_scale_zero_scalar [ModularCoefficients]
    (q F N A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  change Γ ⊢[PRAAx] sequence jetScaleBody N (jetScaleData q F zero A) ≐
    sequence (var 1) N (coeffZero q F)
  refine sequence_congr_bounded jetScaleBody (var 1) N (jetScaleData q F zero A) (coeffZero q F) ?_
  ipra_enter [hi] with [pos] using [subst_inst2, subst_jetScaleData, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  have h2 : Δ ⊢[PRAAx] inst2 (var 1) i (coeffZero q' F') ≐ coeffZero q' F' := by ipra_eval
  exact (jet_scale_body q' F' zero A' i).eqTrans
    ((coeff_scale_zero q' F' (entry A' i) pos).eqTrans h2.eqSymm)

omit [Coefficients] in
private theorem prtr_vecEq_symm (D v1 v2 : PTm n)
    (h : Γ ⊢[PRAAx] polyTowerVecEqFm D v1 v2) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D v2 v1 := by
  unfold polyTowerVecEqFm
  ipra_enter [hj] with [h] using [subst_polyTowerVecEqFm, subst_entry]
  ipra_scope j sh Δ shifting [D, v1, v2]
  exact (poly_towerVecEq_at D' v1' v2' j h hj).eqSymm

omit [Coefficients] in
private theorem prtr_vecEq_trans (D v1 v2 v3 : PTm n)
    (h12 : Γ ⊢[PRAAx] polyTowerVecEqFm D v1 v2)
    (h23 : Γ ⊢[PRAAx] polyTowerVecEqFm D v2 v3) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D v1 v3 := by
  unfold polyTowerVecEqFm
  ipra_enter [hj] with [h12, h23] using [subst_polyTowerVecEqFm, subst_entry]
  ipra_scope j sh Δ shifting [D, v1, v2, v3]
  exact (poly_towerVecEq_at D' v1' v2' j h12 hj).eqTrans
    (poly_towerVecEq_at D' v2' v3' j h23 hj)

omit [Coefficients] in
private theorem prtr_vecEq_of_eq (D : PTm n) {v1 v2 : PTm n}
    (h : Γ ⊢[PRAAx] v1 ≐ v2) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D v1 v2 := by
  unfold polyTowerVecEqFm
  ipra_enter [_hj] with [h] using [subst_entry]
  exact entry_congr h (.eqRefl _)

private def prtrVecTruncBFm (q F N a D v : PTm n) : BFm n :=
  .all D (.eq
    (polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
      (entry (Syn.shift v) (var 0)) (Syn.shift a))
    (entry (Syn.shift v) (var 0)))

private theorem prtr_formula_vecTruncBFm (q F N a D v : PTm n) :
    formula (prtrVecTruncBFm q F N a D v) = polyTowerVecTruncFm q F N a D v := rfl

/-! ## Section 1: Complete `E`-Module & Coordinate Multiplication in `A ≅ E[X]/(X^D - z · u0)` -/

/-- Multiply each coordinate `j < D` of a vector `c` modulo `f0(T)` by an element `e ∈ E`. -/
def polyTowerVecMulE (q F R S N f0 a D e c : PTm n) : PTm n :=
  let data := pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N f0) (pairT a (pairT e c)))
  let qF := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let Nf0 := fstT (sndT (var 1))
  let aec := sndT (sndT (var 1))
  sequence (polyModMul (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT Nf0)
      (sndT Nf0) (fstT aec) (fstT (sndT aec)) (entry (sndT (sndT aec)) (var 0)))
    D data
omit [Coefficients] in
ipra_subst polyTowerVecMulE [subst_sequence, subst_polyModMul, subst_entry]

theorem poly_towerVecMulE_at (q F R S N f0 a D e c j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (polyTowerVecMulE q F R S N f0 a D e c) j ≐
      polyModMul q F R S N f0 a e (entry c j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_polyModMul, subst_entry]

theorem poly_towerVecMulE_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D e c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecMulE q F R S N f0 a D e c) := by
  ipra_enter [hj] with [hq, hF, hR, hf0] using
    [subst_polyTowerVecTruncFm, subst_polyTowerVecMulE, subst_polyTrunc, subst_entry]
  ipra_scope j sh Δ shifting [q, F, R, S, N, f0, a, D, e, c]
  exact (poly_trunc_congr q' F' N' (poly_towerVecMulE_at q' F' R' S' N' f0' a' D' e' c' j hj)
    (.eqRefl a')).eqTrans
    ((poly_modMul_trunc q' F' R' S' N' f0' a' e' (entry c' j) hq hF hR hf0).eqTrans
      (poly_towerVecMulE_at q' F' R' S' N' f0' a' D' e' c' j hj).eqSymm)

/-- Action of `ι_E(e)` on `Φ(c, m)` matches encoding the `E`-scaled vector `polyTowerVecMulE`. -/
theorem poly_towerEncode_mul_embed [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W e c D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N) (_haN : Γ ⊢[PRAAx] le a N)
    (he : Γ ⊢[PRAAx] polyTrunc q F N e a ≐ e)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c)
    (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecMulE q F R S N f0 a D e c) m ≐
      polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e)
        (polyTowerEncode q F R S N G d f0 a W c m) := by
  have himp : Γ ⊢[PRAAx] le m D ⟶
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecMulE q F R S N f0 a D e c) m ≐
        polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e)
          (polyTowerEncode q F R S N G d f0 a W c m) := by
    ipra_induct m using [subst_polyTowerEncode, subst_polyTowerVecMulE, subst_polyModMul, subst_polyTowerEmbed]
    · ipra_enter [_h0] with [hq, hF, hR, hG] using
        [subst_polyTowerEncode, subst_polyTowerVecMulE, subst_polyModMul, subst_polyTowerEmbed]
      exact (poly_towerEncode_zero q F R S N G d f0 a W _).eqTrans
        ((poly_modMul_zero_right q F R S N G d _ hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d (.eqRefl _)
            (poly_towerEncode_zero q F R S N G d f0 a W c).eqSymm))
    · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d, hf0, hf0W, h2a_N, he, hc_tr] using
        [subst_polyTowerEncode, subst_polyTowerVecMulE, subst_polyModMul, subst_polyTowerEmbed,
          subst_polyTowerVecTruncFm]
      ipra_enter [hm'] with [ih, hq, hF, hR, hG, hd, h2d, hf0, hf0W, h2a_N, he, hc_tr] using
        [subst_polyTowerEncode, subst_polyTowerVecMulE, subst_polyModMul, subst_polyTowerEmbed,
          subst_polyTowerVecTruncFm]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, e, c, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hcm'_tr := poly_towerVecTrunc_at q' F' N' a' D' c' m' hc_tr hm'
      have he_term : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a'
              (entry (polyTowerVecMulE q' F' R' S' N' f0' a' D' e' c') m'))
            (polyModPow q' F' R' S' N' G' d' f0' m') ≐
          polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' e')
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m')) :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
            (poly_towerVecMulE_at q' F' R' S' N' f0' a' D' e' c' m' hm')).eqTrans
            (poly_towerEmbed_mul q' F' R' S' N' G' d' f0' W' a' e' (entry c' m')
              hq hF hR hG hd h2d hf0 hf0W h2a_N he hcm'_tr))
          (.eqRefl _)).eqTrans
          (poly_modMul_assoc q' F' R' S' N' G' d' _ _ _ hq hF hR hG h2d)
      refine (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' _ m').eqTrans ?_
      refine (jet_add_congr q' F' N' hprev he_term).eqTrans ?_
      refine (poly_modMul_add_right q' F' R' S' N' G' d' _ _ _ hq hF hR hG).eqSymm.eqTrans ?_
      exact poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m').eqSymm
  exact himp.impE hmD

/-- Decoding `ι_E(e) · P` multiplies every decoded coordinate `Ψ(P)_j` by `e` in `E`. -/
theorem poly_towerDecode_mul_embed [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C e P D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (he : Γ ⊢[PRAAx] polyTrunc q F N e a ≐ e) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C
        (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e) P) D k)
      (polyTowerVecMulE q F R S N f0 a D e (polyTowerDecode q F R S N G d f0 a z U0 W C P D k)) := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N := prtr_le_succ_two_a_of_hN a D N hD hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let vL := polyTowerDecode q F R S N G d f0 a z U0 W C
    (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e) P) D k
  let vP := polyTowerDecode q F R S N G d f0 a z U0 W C P D k
  have hvL_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C
    (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e) P) D k
    hq hF hR hG hf0).andE₁
  have hvP_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P D k
    hq hF hR hG hf0).andE₁
  have hmul_tr := poly_towerVecMulE_trunc q F R S N f0 a D e vP hq hF hR hf0
  have hencL := poly_towerEncode_decode q F R S N f0 a z k U0 W C
    (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e) P) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hencP := poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W vL D ≐
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecMulE q F R S N f0 a D e vP) D :=
    hencL.eqTrans
      ((poly_mod_eq_self_of_trunc q F R S N G d
        (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a e) P) hq hF hR hG
        (poly_modMul_trunc q F R S N G d (polyTowerEmbed q F R S N G d W a e) P hq hF hR hG)).eqTrans
        ((poly_modMul_mod_right q F R S N G d
          (polyTowerEmbed q F R S N G d W a e) P hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_congr q F R S N G d
            (.eqRefl (polyTowerEmbed q F R S N G d W a e)) hencP.eqSymm).eqTrans
            (poly_towerEncode_mul_embed q F R S N G d f0 a W e vP D D
              hq hF hR hG hd h2d hf0 hf0W h2a_N haN he hvP_tr (le_refl D)).eqSymm)))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C vL
    (polyTowerVecMulE q F R S N f0 a D e vP) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hvL_tr hmul_tr hEq

/-- Shift a coordinate vector `c ∈ E^D` by multiplication with `X` modulo `X^D - z · ι_E(u0)`:
coordinate `0` becomes `z · (u0 · c_{D-1})` and coordinate `j + 1` becomes `c_j`. -/
def polyTowerVecMulX (q F R S N f0 a z u0 D c : PTm n) : PTm n :=
  polyTowerVecAdd q F N D (polyTowerShiftVec q F N D c)
    (polyTowerVecSingle q F N D zero
      (jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D)))))
omit [Coefficients] in
ipra_subst polyTowerVecMulX
  [subst_polyTowerVecAdd, subst_polyTowerShiftVec, subst_polyTowerVecSingle,
    subst_jetAct, subst_polyModMul, subst_entry, PTm.subst_pred]

theorem poly_towerVecMulX_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z u0 D c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (hD : Γ ⊢[PRAAx] le one D)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecMulX q F R S N f0 a z u0 D c) := by
  have pos := le_trans Common.one_le_two hq
  have hshift_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerShiftVec q F N D c) := by
    ipra_enter [hj] with [pos, hD, hc_tr] using
      [subst_polyTowerVecTruncFm, subst_polyTowerShiftVec, subst_polyTrunc, subst_entry]
    ipra_scope j sh Δ shifting [q, F, N, a, D, c]
    ipra_cases (zero_or_succ j) as [hz, hs] with [pos, hD, hc_tr, hj]
    · have h0 := (entry_congr (.eqRefl _) hz).eqTrans (poly_towerShiftVec_zero q' F' N' D' c' hD pos)
      exact (poly_trunc_congr q' F' N' h0 (.eqRefl a')).eqTrans
        ((poly_trunc_zero q' F' N' a' pos).eqTrans h0.eqSymm)
    · have hlt := lt_congr hs (.eqRefl D') hj
      have hpred := lt_of_le_of_lt (le_succ_self (pred j)) hlt
      have hcp_tr := poly_towerVecTrunc_at q' F' N' a' D' c' (pred j) hc_tr hpred
      have hcp_red := poly_red_of_trunc q' F' N' (entry c' (pred j)) a' pos hcp_tr
      have hsj := (entry_congr (.eqRefl _) hs).eqTrans
        (poly_towerShiftVec_succ q' F' N' D' c' (pred j) hlt pos hcp_red)
      exact (poly_trunc_congr q' F' N' hsj (.eqRefl a')).eqTrans (hcp_tr.eqTrans hsj.eqSymm)
  have hsingle_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D
      (polyTowerVecSingle q F N D zero
        (jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D))))) := by
    have hact_tr : Γ ⊢[PRAAx] polyTrunc q F N
        (jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D)))) a ≐
        jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D))) :=
      poly_trunc_act q F R S N z _ a pos
        (poly_modMul_trunc q F R S N f0 a u0 (entry c (pred D)) hq hF hR hf0)
    ipra_enter [hj] with [pos, hact_tr] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecSingle, subst_polyTrunc, subst_entry,
        subst_jetAct, subst_polyModMul, PTm.subst_pred]
    ipra_scope j sh Δ shifting [q, F, R, S, N, f0, a, z, u0, D, c]
    let topTerm := jetAct q' F' R' S' N' z' (polyModMul q' F' R' S' N' f0' a' u0' (entry c' (pred D')))
    refine (poly_trunc_congr q' F' N'
      (poly_towerVecSingle_at q' F' N' D' zero topTerm j hj) (.eqRefl a')).eqTrans ?_
    refine (poly_trunc_scale q' F' N' (eqb j zero) topTerm a' pos hact_tr).eqTrans ?_
    exact (poly_towerVecSingle_at q' F' N' D' zero topTerm j hj).eqSymm
  exact poly_towerVecAdd_trunc q F N a D _ _ pos hshift_tr hsingle_tr

theorem poly_towerVecMulX_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z u0 D c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (_hF : Γ ⊢[PRAAx] le one F) (_hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] entry (polyTowerVecMulX q F R S N f0 a z u0 D c) zero ≐
      jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D))) := by
  have pos := le_trans Common.one_le_two hq
  let term := jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D)))
  have hterm_red : Γ ⊢[PRAAx] jetScale q F N one term ≐ term :=
    poly_act_red q F R S N z _ pos
  have hsing0 : Γ ⊢[PRAAx] entry (polyTowerVecSingle q F N D zero term) zero ≐ term :=
    (poly_towerVecSingle_at q F N D zero term zero hD).eqTrans
      ((jet_scale_congr q F N (eqb_of_eq (.eqRefl zero)) (.eqRefl term)).eqTrans hterm_red)
  refine (poly_towerVecAdd_at q F N D _ _ zero hD).eqTrans ?_
  refine (jet_add_congr q F N (poly_towerShiftVec_zero q F N D c hD pos) hsing0).eqTrans ?_
  exact poly_zero_add q F N term pos hterm_red

theorem poly_towerVecMulX_succ [ModularCoefficients]
    (q F R S N f0 a z u0 D c j : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt (succ j) D)
    (hc_red : Γ ⊢[PRAAx] jetScale q F N one (entry c j) ≐ entry c j) :
    Γ ⊢[PRAAx] entry (polyTowerVecMulX q F R S N f0 a z u0 D c) (succ j) ≐ entry c j := by
  let term := jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D)))
  have hm0 : Γ ⊢[PRAAx] eqb (succ j) zero ≐ zero :=
    eqb_of_ne (.impI ((Common.ne_of_lt (zero_lt_succ j)).wk.impE Prf.hyp0.eqSymm))
  have hsing0 : Γ ⊢[PRAAx] entry (polyTowerVecSingle q F N D zero term) (succ j) ≐ jetZero q F N :=
    (poly_towerVecSingle_at q F N D zero term (succ j) hj).eqTrans
      ((jet_scale_congr q F N hm0 (.eqRefl term)).eqTrans (prtr_jet_scale_zero_scalar q F N term pos))
  refine (poly_towerVecAdd_at q F N D _ _ (succ j) hj).eqTrans ?_
  refine (jet_add_congr q F N (poly_towerShiftVec_succ q F N D c j hj pos hc_red) hsing0).eqTrans ?_
  exact poly_add_zero q F N (entry c j) pos hc_red

/-- Encoding `polyTowerVecMulX c` reproduces `Φ(c, D) · f0` in `A`. -/
theorem poly_towerEncode_mul_X_const [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 u0 W c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐
      jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W (polyTowerVecMulX q F R S N f0 a z u0 D c) D ≐
      polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c D) f0 := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N := prtr_le_succ_two_a_of_hN a D N hD hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hpred_lt : Γ ⊢[PRAAx] lt (pred D) D :=
    le_congr (Common.pos_of_one_le hD) (.eqRefl D) (le_refl D)
  have hcp_tr := poly_towerVecTrunc_at q F N a D c (pred D) hc_tr hpred_lt
  let term := jetAct q F R S N z (polyModMul q F R S N f0 a u0 (entry c (pred D)))
  have hterm_red : Γ ⊢[PRAAx] jetScale q F N one term ≐ term := poly_act_red q F R S N z _ pos
  have hsingle_eq : Γ ⊢[PRAAx]
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecSingle q F N D zero term) D ≐
      jetAct q F R S N z (polyModMul q F R S N G d U0
        (polyTowerEmbed q F R S N G d W a (entry c (pred D)))) := by
    have h0lt : Γ ⊢[PRAAx] lt zero D := hD
    have hemb_term : Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a term ≐
        jetAct q F R S N z (polyModMul q F R S N G d U0
          (polyTowerEmbed q F R S N G d W a (entry c (pred D)))) :=
      (poly_towerEmbed_act q F R S N G d W a z _ hq hF hR hG haN).eqTrans
        (jet_act_congr q F R S N (.eqRefl z)
          ((poly_towerEmbed_mul q F R S N G d f0 W a u0 (entry c (pred D))
            hq hF hR hG hd h2d hf0 hf0W h2a_N hu0 hcp_tr).eqTrans
            ((poly_modMul_congr q F R S N G d hU0_emb.eqSymm (.eqRefl _)).eqTrans
              (poly_modMul_mod_left q F R S N G d U0 _ hq hF hR hG))))
    exact (poly_towerEncode_single q F R S N G d f0 a W D zero term D hq hF hR hG haN
      hterm_red h0lt (le_refl D)).eqTrans
      ((poly_modMul_congr q F R S N G d (.eqRefl _)
        (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)).eqTrans
        ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqTrans
          ((poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
            (poly_towerEmbed_trunc q F R S N G d W a term hq hF hR hG)).eqTrans hemb_term)))
  have hsum := poly_towerEncode_add q F R S N G d f0 a W
    (polyTowerShiftVec q F N D c) (polyTowerVecSingle q F N D zero term) D D
    hq hF hR hG haN (le_refl D)
  have hmulX := poly_towerEncode_mul_X q F R S N f0 a z U0 W c D
    hq hF hR hf0 ha hD hU0 hN1 haN hc_tr
  exact hsum.eqTrans ((jet_add_congr q F N (.eqRefl _) hsingle_eq).eqTrans hmulX.eqSymm)

/-- Decoding `P · X` applies `polyTowerVecMulX` to `Ψ(P)`. -/
theorem poly_towerDecode_mul_X_const [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C P D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (polyModMul q F R S N G d P f0) D k)
      (polyTowerVecMulX q F R S N f0 a z u0 D (polyTowerDecode q F R S N G d f0 a z U0 W C P D k)) := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let vL := polyTowerDecode q F R S N G d f0 a z U0 W C (polyModMul q F R S N G d P f0) D k
  let vP := polyTowerDecode q F R S N G d f0 a z U0 W C P D k
  have hvL_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C
    (polyModMul q F R S N G d P f0) D k hq hF hR hG hf0).andE₁
  have hvP_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P D k
    hq hF hR hG hf0).andE₁
  have hmul_tr := poly_towerVecMulX_trunc q F R S N f0 a z u0 D vP hq hF hR hf0 hD hvP_tr
  have hencL := poly_towerEncode_decode q F R S N f0 a z k U0 W C (polyModMul q F R S N G d P f0) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hencP := poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W vL D ≐
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecMulX q F R S N f0 a z u0 D vP) D :=
    hencL.eqTrans
      ((poly_mod_eq_self_of_trunc q F R S N G d (polyModMul q F R S N G d P f0) hq hF hR hG
        (poly_modMul_trunc q F R S N G d P f0 hq hF hR hG)).eqTrans
        ((poly_modMul_mod_left q F R S N G d P f0 hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_congr q F R S N G d hencP.eqSymm (.eqRefl f0)).eqTrans
            (poly_towerEncode_mul_X_const q F R S N f0 a z U0 u0 W vP D
              hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hvP_tr).eqSymm)))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C vL
    (polyTowerVecMulX q F R S N f0 a z u0 D vP) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hvL_tr hmul_tr hEq

private def polyTowerVecMulPowXData (q F R S N f0 a z u0 D c : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N f0) (pairT a z)))
        (pairT (pairT u0 D) c)
omit [Coefficients] in
ipra_subst polyTowerVecMulPowXData

private def polyTowerVecMulPowXStart : PTm 1 := sndT (sndT (var 0))

private def polyTowerVecMulPowXStep : PTm 3 :=
  let L := fstT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let Nf0 := fstT (sndT L)
  let az := sndT (sndT L)
  let uD := fstT (sndT (var 2))
  polyTowerVecMulX (fstT qF) (sndT qF) (fstT rs) (sndT rs)
    (fstT Nf0) (sndT Nf0) (fstT az) (sndT az) (fstT uD) (sndT uD) (var 1)

/-- Iterated action of `X^r` on coordinate vector `c ∈ E^D`. -/
def polyTowerVecMulPowX (q F R S N f0 a z u0 D c r : PTm n) : PTm n :=
  ap2 (rec2 polyTowerVecMulPowXStart polyTowerVecMulPowXStep) r
    (polyTowerVecMulPowXData q F R S N f0 a z u0 D c)
omit [Coefficients] in
ipra_subst polyTowerVecMulPowX [subst_ap2, subst_polyTowerVecMulPowXData]

theorem poly_towerVecMulPowX_zero (q F R S N f0 a z u0 D c : PTm n) :
    Γ ⊢[PRAAx] polyTowerVecMulPowX q F R S N f0 a z u0 D c zero ≐ c := by
  refine (rec2_zero polyTowerVecMulPowXStart polyTowerVecMulPowXStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerVecMulPowXStart
    (polyTowerVecMulPowXData q F R S N f0 a z u0 D c) ≐ _
  ipra_eval [inst1, polyTowerVecMulPowXStart, polyTowerVecMulPowXData]

theorem poly_towerVecMulPowX_succ (q F R S N f0 a z u0 D c r : PTm n) :
    Γ ⊢[PRAAx] polyTowerVecMulPowX q F R S N f0 a z u0 D c (succ r) ≐
      polyTowerVecMulX q F R S N f0 a z u0 D (polyTowerVecMulPowX q F R S N f0 a z u0 D c r) := by
  refine (rec2_succ polyTowerVecMulPowXStart polyTowerVecMulPowXStep r _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerVecMulPowXStep r
    (polyTowerVecMulPowX q F R S N f0 a z u0 D c r)
    (polyTowerVecMulPowXData q F R S N f0 a z u0 D c) ≐ _
  ipra_eval [polyTowerVecMulPowXStep, polyTowerVecMulPowXData, subst_polyTowerVecMulX]

theorem poly_towerVecMulPowX_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z u0 D c r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (hD : Γ ⊢[PRAAx] le one D)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecMulPowX q F R S N f0 a z u0 D c r) := by
  let A : BFm (n + 1) := prtrVecTruncBFm (Syn.shift q) (Syn.shift F) (Syn.shift N)
    (Syn.shift a) (Syn.shift D)
    (polyTowerVecMulPowX (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      (Syn.shift f0) (Syn.shift a) (Syn.shift z) (Syn.shift u0) (Syn.shift D) (Syn.shift c) (var 0))
  have hAt : (formula A).subst (Syn.inst r) =
      polyTowerVecTruncFm q F N a D (polyTowerVecMulPowX q F R S N f0 a z u0 D c r) := by
    simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulPowX,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  rw [← hAt]
  refine Foundations.BoundedSyntaxInduction.induction_at A r ?_ ?_
  · simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulPowX,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    ipra_rw [poly_towerVecMulPowX_zero] using [subst_polyTowerVecTruncFm]
    exact hc_tr
  · simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulPowX,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_step [ih] with [hq, hF, hR, hf0, hD] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecMulPowX]
    ipra_scope r' sh Δ shifting [q, F, R, S, N, f0, a, z, u0, D, c]
    ipra_rw [poly_towerVecMulPowX_succ] using [subst_polyTowerVecTruncFm]
    exact poly_towerVecMulX_trunc q' F' R' S' N' f0' a' z' u0' D' _ hq hF hR hf0 hD ih

theorem poly_towerEncode_mulPowX [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 u0 W c D r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐
      jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W
        (polyTowerVecMulPowX q F R S N f0 a z u0 D c r) D ≐
      polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c D)
        (polyModPow q F R S N G d f0 r) := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  dsimp only [G, d]
  dsimp only [G, d] at hd h2d hG
  ipra_induct r using [subst_polyTowerEncode, subst_polyTowerVecMulPowX, subst_polyModMul,
    subst_polyModPow, subst_polyRamifiedMod, PTm.subst_mul]
  · exact (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W)
      (poly_towerVecMulPowX_zero q F R S N f0 a z u0 D c) (.eqRefl D)).eqTrans
      ((poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
        (poly_towerEncode_trunc q F R S N G d f0 a W c D hq hF hR hG)).eqSymm.eqTrans
        ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqSymm.eqTrans
          (poly_modMul_congr q F R S N G d (.eqRefl _)
            (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd).eqSymm)))
  · ipra_step [ih] with [hq, hF, hR, hf0, ha, hD, hU0, hN, hf0W, hu0, hU0_emb, hc_tr, h2d, hG] using
      [subst_polyTowerEncode, subst_polyTowerVecMulPowX, subst_polyModMul, subst_polyModPow,
        subst_polyRamifiedMod, PTm.subst_mul, subst_polyMonic, subst_polyTrunc,
        subst_polyCompMod, subst_jetZero, subst_polyMod, subst_polyTowerEmbed,
        subst_polyTowerVecTruncFm]
    ipra_scope r' sh Δ shifting [q, F, R, S, N, f0, a, z, U0, u0, W, c, D]
    let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
    let d' := a' * D'
    have hvr_tr := poly_towerVecMulPowX_trunc q' F' R' S' N' f0' a' z' u0' D' c' r'
      hq hF hR hf0 hD hc_tr
    refine (poly_towerEncode_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W')
      (poly_towerVecMulPowX_succ q' F' R' S' N' f0' a' z' u0' D' c' r') (.eqRefl D')).eqTrans ?_
    refine (poly_towerEncode_mul_X_const q' F' R' S' N' f0' a' z' U0' u0' W'
      (polyTowerVecMulPowX q' F' R' S' N' f0' a' z' u0' D' c' r') D'
      hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hvr_tr).eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl f0')).eqTrans ?_
    exact (poly_modMul_assoc q' F' R' S' N' G' d' _ _ f0' hq hF hR hG h2d).eqTrans
      (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
        (poly_modPow_succ q' F' R' S' N' G' d' f0' r').eqSymm)

private def polyTowerVecMulLoopData (q F R S N f0 a z u0 D c1 c2 : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N f0) (pairT a z)))
        (pairT (pairT u0 D) (pairT c1 c2))
omit [Coefficients] in
ipra_subst polyTowerVecMulLoopData

private def polyTowerVecMulLoopStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let Nf0 := fstT (sndT L)
  let uD := fstT (sndT (var 0))
  polyTowerVecZero (fstT qF) (sndT qF) (fstT Nf0) (sndT uD)

private def polyTowerVecMulLoopStep : PTm 3 :=
  let L := fstT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let Nf0 := fstT (sndT L)
  let az := sndT (sndT L)
  let R1 := sndT (var 2)
  let uD := fstT R1
  let cc := sndT R1
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT Nf0
  let f0 := sndT Nf0
  let a := fstT az
  let z := sndT az
  let u0 := fstT uD
  let D := sndT uD
  let c1 := fstT cc
  let c2 := sndT cc
  polyTowerVecAdd q F N D (var 1)
    (polyTowerVecMulE q F R S N f0 a D (entry c2 (var 0))
      (polyTowerVecMulPowX q F R S N f0 a z u0 D c1 (var 0)))

def polyTowerVecMulLoop (q F R S N f0 a z u0 D c1 c2 r : PTm n) : PTm n :=
  ap2 (rec2 polyTowerVecMulLoopStart polyTowerVecMulLoopStep) r
    (polyTowerVecMulLoopData q F R S N f0 a z u0 D c1 c2)
omit [Coefficients] in
ipra_subst polyTowerVecMulLoop [subst_ap2, subst_polyTowerVecMulLoopData]

/-- Coordinatewise ramified multiplication `(c1, c2) ↦ c1 * c2` inside `E^D` representing
`E[X]/(X^D - z · ι_E(u0))`. -/
def polyTowerVecMul (q F R S N f0 a z u0 D c1 c2 : PTm n) : PTm n :=
  polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 D
omit [Coefficients] in
ipra_subst polyTowerVecMul [subst_polyTowerVecMulLoop]

theorem poly_towerVecMulLoop_zero (q F R S N f0 a z u0 D c1 c2 : PTm n) :
    Γ ⊢[PRAAx] polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 zero ≐
      polyTowerVecZero q F N D := by
  refine (rec2_zero polyTowerVecMulLoopStart polyTowerVecMulLoopStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerVecMulLoopStart
    (polyTowerVecMulLoopData q F R S N f0 a z u0 D c1 c2) ≐ _
  ipra_eval [inst1, polyTowerVecMulLoopStart, polyTowerVecMulLoopData, subst_polyTowerVecZero]

theorem poly_towerVecMulLoop_succ (q F R S N f0 a z u0 D c1 c2 r : PTm n) :
    Γ ⊢[PRAAx] polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 (succ r) ≐
      polyTowerVecAdd q F N D (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r)
        (polyTowerVecMulE q F R S N f0 a D (entry c2 r)
          (polyTowerVecMulPowX q F R S N f0 a z u0 D c1 r)) := by
  refine (rec2_succ polyTowerVecMulLoopStart polyTowerVecMulLoopStep r _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerVecMulLoopStep r
    (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r)
    (polyTowerVecMulLoopData q F R S N f0 a z u0 D c1 c2) ≐ _
  ipra_eval [polyTowerVecMulLoopStep, polyTowerVecMulLoopData,
    subst_polyTowerVecAdd, subst_polyTowerVecMulE, subst_entry, subst_polyTowerVecMulPowX]

theorem poly_towerVecMulLoop_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z u0 D c1 c2 r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r) := by
  have pos := le_trans Common.one_le_two hq
  let A : BFm (n + 1) := prtrVecTruncBFm (Syn.shift q) (Syn.shift F) (Syn.shift N)
    (Syn.shift a) (Syn.shift D)
    (polyTowerVecMulLoop (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      (Syn.shift f0) (Syn.shift a) (Syn.shift z) (Syn.shift u0) (Syn.shift D)
      (Syn.shift c1) (Syn.shift c2) (var 0))
  have hAt : (formula A).subst (Syn.inst r) =
      polyTowerVecTruncFm q F N a D (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r) := by
    simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulLoop,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  rw [← hAt]
  refine Foundations.BoundedSyntaxInduction.induction_at A r ?_ ?_
  · simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulLoop,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    ipra_rw [poly_towerVecMulLoop_zero] using [subst_polyTowerVecTruncFm]
    ipra_enter [hj] with [pos] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecZero, subst_polyTrunc, subst_entry]
    ipra_scope j sh Δ shifting [q, F, N, a, D]
    have h0 := poly_towerVecZero_at q' F' N' D' j hj
    exact (poly_trunc_congr q' F' N' h0 (.eqRefl a')).eqTrans
      ((poly_trunc_zero q' F' N' a' pos).eqTrans h0.eqSymm)
  · simp only [A, prtr_formula_vecTruncBFm, subst_polyTowerVecTruncFm, subst_polyTowerVecMulLoop,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_step [ih] with [pos, hq, hF, hR, hf0] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecMulLoop]
    ipra_scope r' sh Δ shifting [q, F, R, S, N, f0, a, z, u0, D, c1, c2]
    ipra_rw [poly_towerVecMulLoop_succ] using [subst_polyTowerVecTruncFm]
    exact poly_towerVecAdd_trunc q' F' N' a' D' _ _ pos ih
      (poly_towerVecMulE_trunc q' F' R' S' N' f0' a' D' (entry c2' r')
        (polyTowerVecMulPowX q' F' R' S' N' f0' a' z' u0' D' c1' r') hq hF hR hf0)

theorem poly_towerVecMul_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z u0 D c1 c2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D (polyTowerVecMul q F R S N f0 a z u0 D c1 c2) :=
  poly_towerVecMulLoop_trunc q F R S N f0 a z u0 D c1 c2 D hq hF hR hf0

theorem poly_towerEncode_mul_loop [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 u0 W c1 c2 D r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐
      jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2)
    (hrD : Γ ⊢[PRAAx] le r D) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W
        (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r) D ≐
      polyModMul q F R S N G d
        (polyTowerEncode q F R S N G d f0 a W c1 D)
        (polyTowerEncode q F R S N G d f0 a W c2 r) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N := prtr_le_succ_two_a_of_hN a D N hD hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  dsimp only [G, d] at hd h2d hG
  have hzero : Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D (polyTowerVecZero q F N D) := by
    unfold polyTowerVecZeroFm
    ipra_enter [hj] using [subst_polyTowerVecZero, subst_jetZero]
    ipra_scope j sh Δ shifting [q, F, N, D]
    exact poly_towerVecZero_at q' F' N' D' j hj
  have himp : Γ ⊢[PRAAx] le r D ⟶
      polyTowerEncode q F R S N G d f0 a W
          (polyTowerVecMulLoop q F R S N f0 a z u0 D c1 c2 r) D ≐
        polyModMul q F R S N G d
          (polyTowerEncode q F R S N G d f0 a W c1 D)
          (polyTowerEncode q F R S N G d f0 a W c2 r) := by
    dsimp only [G, d]
    ipra_induct r using [subst_polyTowerEncode, subst_polyTowerVecMulLoop, subst_polyModMul,
      subst_polyRamifiedMod, PTm.subst_mul]
    · ipra_enter [_h0] with [hq, hF, hR, hG, haN, hzero] using
        [subst_polyTowerEncode, subst_polyTowerVecMulLoop, subst_polyModMul,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyTowerVecZero, subst_jetZero]
      exact (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W)
        (poly_towerVecMulLoop_zero q F R S N f0 a z u0 D c1 c2) (.eqRefl D)).eqTrans
        ((poly_towerEncode_zero_of_entries q F R S N G d f0 a W
          (polyTowerVecZero q F N D) D D hq hF hR hG haN (le_refl D) hzero).eqTrans
          ((poly_modMul_zero_right q F R S N G d
            (polyTowerEncode q F R S N G d f0 a W c1 D) hq hF hR hG).eqSymm.eqTrans
            (poly_modMul_congr q F R S N G d (.eqRefl (polyTowerEncode q F R S N G d f0 a W c1 D))
              (poly_towerEncode_zero q F R S N G d f0 a W c2).eqSymm)))
    · ipra_step [ih] with [pos, hq, hF, hR, hf0, ha, hD, hU0, hN, hf0W, hu0, hU0_emb, hc1_tr, hc2_tr,
        hd, h2d, haN, h2a_N, hG] using
        [subst_polyTowerEncode, subst_polyTowerVecMulLoop, subst_polyModMul,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyMonic, subst_polyTrunc,
          subst_polyCompMod, subst_jetZero, subst_polyMod, subst_polyTowerEmbed,
          subst_polyTowerVecTruncFm]
      ipra_enter [hr'] with [ih, pos, hq, hF, hR, hf0, ha, hD, hU0, hN, hf0W, hu0, hU0_emb,
          hc1_tr, hc2_tr, hd, h2d, haN, h2a_N, hG] using
        [subst_polyTowerEncode, subst_polyTowerVecMulLoop, subst_polyModMul,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyMonic, subst_polyTrunc,
          subst_polyCompMod, subst_jetZero, subst_polyMod, subst_polyTowerEmbed,
          subst_polyTowerVecTruncFm]
      ipra_scope r' sh Δ shifting [q, F, R, S, N, f0, a, z, U0, u0, W, c1, c2, D]
      let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
      let d' := a' * D'
      have hprev := ih.impE (le_trans (le_succ_self r') hr')
      have hvr_tr := poly_towerVecMulPowX_trunc q' F' R' S' N' f0' a' z' u0' D' c1' r'
        hq hF hR hf0 hD hc1_tr
      have hc2r_tr := poly_towerVecTrunc_at q' F' N' a' D' c2' r' hc2_tr hr'
      have hterm : Δ ⊢[PRAAx]
          polyTowerEncode q' F' R' S' N' G' d' f0' a' W'
            (polyTowerVecMulE q' F' R' S' N' f0' a' D' (entry c2' r')
              (polyTowerVecMulPowX q' F' R' S' N' f0' a' z' u0' D' c1' r')) D' ≐
          polyModMul q' F' R' S' N' G' d' (polyTowerEncode q' F' R' S' N' G' d' f0' a' W' c1' D')
            (polyModMul q' F' R' S' N' G' d'
              (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c2' r'))
              (polyModPow q' F' R' S' N' G' d' f0' r')) :=
        (poly_towerEncode_mul_embed q' F' R' S' N' G' d' f0' a' W' (entry c2' r') _ D' D'
          hq hF hR hG hd h2d hf0 hf0W h2a_N haN hc2r_tr hvr_tr (le_refl D')).eqTrans
          ((poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
            (poly_towerEncode_mulPowX q' F' R' S' N' f0' a' z' U0' u0' W' c1' D' r'
              hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr)).eqTrans
            ((poly_modMul_assoc q' F' R' S' N' G' d' _ _ _ hq hF hR hG h2d).eqSymm.eqTrans
              ((poly_modMul_congr q' F' R' S' N' G' d'
                (poly_modMul_comm q' F' R' S' N' G' d' _ _ hq hF) (.eqRefl _)).eqTrans
                (poly_modMul_assoc q' F' R' S' N' G' d' _ _ _ hq hF hR hG h2d))))
      refine (poly_towerEncode_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W')
        (poly_towerVecMulLoop_succ q' F' R' S' N' f0' a' z' u0' D' c1' c2' r') (.eqRefl D')).eqTrans ?_
      refine (poly_towerEncode_add q' F' R' S' N' G' d' f0' a' W' _ _ D' D'
        hq hF hR hG haN (le_refl D')).eqTrans ?_
      refine (jet_add_congr q' F' N' hprev hterm).eqTrans ?_
      refine (poly_modMul_add_right q' F' R' S' N' G' d' _ _ _ hq hF hR hG).eqSymm.eqTrans ?_
      exact poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c2' r').eqSymm
  exact himp.impE hrD

/-- **Fundamental Multiplication Law (`Φ` is multiplicative)**:
`Φ(polyTowerVecMul c1 c2) ≡ Φ(c1) · Φ(c2) (mod G, T^N)`. -/
theorem poly_towerEncode_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 u0 W c1 c2 D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐
      jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W
        (polyTowerVecMul q F R S N f0 a z u0 D c1 c2) D ≐
      polyModMul q F R S N G d
        (polyTowerEncode q F R S N G d f0 a W c1 D)
        (polyTowerEncode q F R S N G d f0 a W c2 D) :=
  poly_towerEncode_mul_loop q F R S N f0 a z U0 u0 W c1 c2 D D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr hc2_tr (le_refl D)

/-- **Ring Homomorphism Law (`Ψ` is multiplicative)**:
`Ψ(P1 · P2)` equals `polyTowerVecMul (Ψ(P1)) (Ψ(P2))` entrywise on `E^D`. -/
theorem poly_towerDecode_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C P1 P2 D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (polyModMul q F R S N G d P1 P2) D k)
      (polyTowerVecMul q F R S N f0 a z u0 D
        (polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k)
        (polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k)) := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let vL := polyTowerDecode q F R S N G d f0 a z U0 W C (polyModMul q F R S N G d P1 P2) D k
  let v1 := polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k
  have hvL_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C
    (polyModMul q F R S N G d P1 P2) D k hq hF hR hG hf0).andE₁
  have hv1_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P1 D k
    hq hF hR hG hf0).andE₁
  have hv2_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P2 D k
    hq hF hR hG hf0).andE₁
  have hmul_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D v1 v2 hq hF hR hf0
  have hencL := poly_towerEncode_decode q F R S N f0 a z k U0 W C (polyModMul q F R S N G d P1 P2) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc1 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P1 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc2 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P2 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W vL D ≐
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecMul q F R S N f0 a z u0 D v1 v2) D :=
    hencL.eqTrans
      ((poly_mod_eq_self_of_trunc q F R S N G d (polyModMul q F R S N G d P1 P2) hq hF hR hG
        (poly_modMul_trunc q F R S N G d P1 P2 hq hF hR hG)).eqTrans
        ((poly_modMul_mod_left q F R S N G d P1 P2 hq hF hR hG).eqSymm.eqTrans
          ((poly_modMul_mod_right q F R S N G d (polyMod q F R S N G d P1) P2 hq hF hR hG).eqSymm.eqTrans
            ((poly_modMul_congr q F R S N G d henc1.eqSymm henc2.eqSymm).eqTrans
              (poly_towerEncode_mul q F R S N f0 a z U0 u0 W v1 v2 D
                hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hv1_tr hv2_tr).eqSymm))))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C vL
    (polyTowerVecMul q F R S N f0 a z u0 D v1 v2) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hvL_tr hmul_tr hEq

theorem poly_towerVecMul_comm [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C c1 c2 D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerVecMul q F R S N f0 a z u0 D c1 c2)
      (polyTowerVecMul q F R S N f0 a z u0 D c2 c1) := by
  have hm1 := poly_towerVecMul_trunc q F R S N f0 a z u0 D c1 c2 hq hF hR hf0
  have hm2 := poly_towerVecMul_trunc q F R S N f0 a z u0 D c2 c1 hq hF hR hf0
  have h1 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c1 c2 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr hc2_tr
  have h2 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c2 c1 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc2_tr hc1_tr
  have hEq := h1.eqTrans ((poly_modMul_comm q F R S N _ (a * D) _ _ hq hF).eqTrans h2.eqSymm)
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C _ _ D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hm1 hm2 hEq

theorem poly_towerVecMul_assoc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C c1 c2 c3 D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2)
    (hc3_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c3) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerVecMul q F R S N f0 a z u0 D (polyTowerVecMul q F R S N f0 a z u0 D c1 c2) c3)
      (polyTowerVecMul q F R S N f0 a z u0 D c1 (polyTowerVecMul q F R S N f0 a z u0 D c2 c3)) := by
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N (prtr_le_two_mul_one_of_succ d a N hN)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let c12 := polyTowerVecMul q F R S N f0 a z u0 D c1 c2
  let c23 := polyTowerVecMul q F R S N f0 a z u0 D c2 c3
  let cL := polyTowerVecMul q F R S N f0 a z u0 D c12 c3
  let cR := polyTowerVecMul q F R S N f0 a z u0 D c1 c23
  have h12_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c1 c2 hq hF hR hf0
  have h23_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c2 c3 hq hF hR hf0
  have hL_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c12 c3 hq hF hR hf0
  have hR_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c1 c23 hq hF hR hf0
  have h12 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c1 c2 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr hc2_tr
  have h23 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c2 c3 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc2_tr hc3_tr
  have hL := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c12 c3 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb h12_tr hc3_tr
  have hR' := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c1 c23 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr h23_tr
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W cL D ≐
      polyTowerEncode q F R S N G d f0 a W cR D :=
    hL.eqTrans ((poly_modMul_congr q F R S N G d h12
      (.eqRefl (polyTowerEncode q F R S N G d f0 a W c3 D))).eqTrans
      ((poly_modMul_assoc q F R S N G d _ _ _ hq hF hR hG h2d).eqTrans
        ((poly_modMul_congr q F R S N G d
          (.eqRefl (polyTowerEncode q F R S N G d f0 a W c1 D)) h23.eqSymm).eqTrans hR'.eqSymm)))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C cL cR D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hL_tr hR_tr hEq

theorem poly_towerVecMul_add_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C c1 c2 c3 D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2)
    (hc3_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c3) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerVecMul q F R S N f0 a z u0 D (polyTowerVecAdd q F N D c1 c2) c3)
      (polyTowerVecAdd q F N D
        (polyTowerVecMul q F R S N f0 a z u0 D c1 c3)
        (polyTowerVecMul q F R S N f0 a z u0 D c2 c3)) := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N (prtr_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let csum := polyTowerVecAdd q F N D c1 c2
  let cm1 := polyTowerVecMul q F R S N f0 a z u0 D c1 c3
  let cm2 := polyTowerVecMul q F R S N f0 a z u0 D c2 c3
  let cL := polyTowerVecMul q F R S N f0 a z u0 D csum c3
  let cR := polyTowerVecAdd q F N D cm1 cm2
  have hsum_tr := poly_towerVecAdd_trunc q F N a D c1 c2 pos hc1_tr hc2_tr
  have hm1_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c1 c3 hq hF hR hf0
  have hm2_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D c2 c3 hq hF hR hf0
  have hL_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D csum c3 hq hF hR hf0
  have hR_tr := poly_towerVecAdd_trunc q F N a D cm1 cm2 pos hm1_tr hm2_tr
  have hL := poly_towerEncode_mul q F R S N f0 a z U0 u0 W csum c3 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hsum_tr hc3_tr
  have hm1 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c1 c3 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc1_tr hc3_tr
  have hm2 := poly_towerEncode_mul q F R S N f0 a z U0 u0 W c2 c3 D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb hc2_tr hc3_tr
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W cL D ≐
      polyTowerEncode q F R S N G d f0 a W cR D :=
    hL.eqTrans ((poly_modMul_congr q F R S N G d
      (poly_towerEncode_add q F R S N G d f0 a W c1 c2 D D hq hF hR hG haN (le_refl D))
      (.eqRefl (polyTowerEncode q F R S N G d f0 a W c3 D))).eqTrans
      ((poly_modMul_add_left q F R S N G d _ _ _ hq hF hR hG).eqTrans
        ((jet_add_congr q F N hm1.eqSymm hm2.eqSymm).eqTrans
          (poly_towerEncode_add q F R S N G d f0 a W cm1 cm2 D D hq hF hR hG haN (le_refl D)).eqSymm)))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C cL cR D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hL_tr hR_tr hEq

theorem poly_towerVecMul_unit_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 u0 W C c D : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hU0_emb : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 ≐
      polyTowerEmbed q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) W a u0)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerVecMul q F R S N f0 a z u0 D
        (polyTowerVecSingle q F N D zero (jetUnit q F R S N)) c) c := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have haD : Γ ⊢[PRAAx] le a d := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N (prtr_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let uvec := polyTowerVecSingle q F N D zero (jetUnit q F R S N)
  have hu_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetUnit q F R S N) a ≐ jetUnit q F R S N :=
    poly_trunc_unit q F R S N a hq hF hR ha
  have huvec_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D uvec := by
    dsimp only [uvec]
    ipra_enter [hj] with [pos, hu_tr] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecSingle, subst_polyTrunc, subst_entry, subst_jetUnit]
    ipra_scope j sh Δ shifting [q, F, R, S, N, a, D]
    refine (poly_trunc_congr q' F' N'
      (poly_towerVecSingle_at q' F' N' D' zero (jetUnit q' F' R' S' N') j hj) (.eqRefl a')).eqTrans ?_
    refine (poly_trunc_scale q' F' N' (eqb j zero) (jetUnit q' F' R' S' N') a' pos hu_tr).eqTrans ?_
    exact (poly_towerVecSingle_at q' F' N' D' zero (jetUnit q' F' R' S' N') j hj).eqSymm
  have huvec_enc : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W uvec D ≐
      jetUnit q F R S N :=
    (poly_towerEncode_single q F R S N G d f0 a W D zero (jetUnit q F R S N) D hq hF hR hG haN
      (prtr_unit_red q F R S N hq hF hR) hD (le_refl D)).eqTrans
      ((poly_modMul_congr q F R S N G d
        (poly_towerEmbed_unit q F R S N G d W a hq hF hR hG hd ha haN)
        (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)).eqTrans
        ((poly_modMul_unit_left q F R S N G d (jetUnit q F R S N) hq hF hR hG hd).eqTrans
          (poly_mod_unit q F R S N G d hq hF hR hG hd)))
  have hL_tr := poly_towerVecMul_trunc q F R S N f0 a z u0 D uvec c hq hF hR hf0
  have hL_enc := poly_towerEncode_mul q F R S N f0 a z U0 u0 W uvec c D
    hq hF hR hf0 ha hD hU0 hN hf0W hu0 hU0_emb huvec_tr hc_tr
  have hEq := hL_enc.eqTrans ((poly_modMul_congr q F R S N G d huvec_enc (.eqRefl _)).eqTrans
    ((poly_modMul_unit_left q F R S N G d _ hq hF hR hG hd).eqTrans
      (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
        (poly_towerEncode_trunc q F R S N G d f0 a W c D hq hF hR hG))))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C _ c D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hL_tr hc_tr hEq

/-! ## Section 2: General Ramified Residue Ring Homomorphism & Exact Sequence -/

/-- Canonical ramified residue ring homomorphism `A → R'[T]/(φ(f0)^I)`:
applies `jetMap φ N x` entrywise and reduces modulo `(jetMap φ N x f0)^I`. -/
def polyRamifiedResProj (φ : PTm 2) (q₂ F₂ R₂ S₂ x N f0 a I P : PTm n) : PTm n :=
  polyMod q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I) (a * I) (jetMap φ N x P)
omit [Coefficients] in
ipra_subst polyRamifiedResProj [subst_polyMod, subst_jetPower, subst_jetMap, PTm.subst_mul]

theorem poly_ramifiedResProj_congr (φ : PTm 2) (q₂ F₂ R₂ S₂ x N f0 a I : PTm n)
    {P P' : PTm n} (hP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P' :=
  poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I) (jet_map_congr φ N x hP)

theorem poly_ramifiedResProj_trunc [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I P : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyTrunc q₂ F₂ N
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P) (a * I) ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact poly_mod_trunc q₂ F₂ R₂ S₂ N _ (a * I) (jetMap φ N x P) hq₂ hF₂ hR₂ hGI

theorem poly_ramifiedResProj_zero [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetZero q₁ F₁ N) ≐ jetZero q₂ F₂ N := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ)).eqTrans
    (poly_mod_zero q₂ F₂ R₂ S₂ N _ (a * I) hq₂ hF₂ hR₂ hGI)

theorem poly_ramifiedResProj_unit [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetUnit q₁ F₁ R₁ S₁ N) ≐
      jetUnit q₂ F₂ R₂ S₂ N := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have haI_ge : Γ ⊢[PRAAx] le one (a * I) := le_trans ha (prtr_mul_le_self_left a I hI)
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_unit φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ)).eqTrans
    (poly_mod_unit q₂ F₂ R₂ S₂ N _ (a * I) hq₂ hF₂ hR₂ hGI haI_ge)

theorem poly_ramifiedResProj_add [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetAdd q₁ F₁ N A B) ≐
      jetAdd q₂ F₂ N (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I B) := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_add φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N A B hφ)).eqTrans
    (poly_mod_add q₂ F₂ R₂ S₂ N _ (a * I) (jetMap φ N x A) (jetMap φ N x B) hq₂ hF₂ hR₂ hGI)

theorem poly_ramifiedResProj_sub [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (polySub q₁ F₁ N A B) ≐
      polySub q₂ F₂ N (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I B) := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_polySub φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N A B hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ)).eqTrans
    ((poly_mod_add q₂ F₂ R₂ S₂ N _ (a * I) (jetMap φ N x A)
      (polyNeg q₂ F₂ N (jetMap φ N x B)) hq₂ hF₂ hR₂ hGI).eqTrans
      (jet_add_congr q₂ F₂ N (.eqRefl _)
        (poly_mod_scale q₂ F₂ R₂ S₂ N _ (a * I) (pred q₂) (jetMap φ N x B) hq₂ hF₂ hR₂ hGI)))

theorem poly_ramifiedResProj_scale [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I c A : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetScale q₁ F₁ N c A) ≐
      jetScale q₂ F₂ N c (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_scale_of_hom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N c A hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ)).eqTrans
    (poly_mod_scale q₂ F₂ R₂ S₂ N _ (a * I) c (jetMap φ N x A) hq₂ hF₂ hR₂ hGI)

theorem poly_ramifiedResProj_act [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I c A : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetAct q₁ F₁ R₁ S₁ N c A) ≐
      jetAct q₂ F₂ R₂ S₂ N (inst2 φ c x) (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) := by
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N _ (a * I)
    (jet_map_jetAct φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N c A hφ)).eqTrans
    (poly_mod_act q₂ F₂ R₂ S₂ N _ (a * I) (inst2 φ c x) (jetMap φ N x A) hq₂ hF₂ hR₂ hGI)

omit [Coefficients] in
private theorem prtr_succ_pred (a : PTm n) (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] succ (pred a) ≐ a :=
  let split : Γ ⊢[PRAAx] a ≐ succ (monus a one) :=
    (eq_add_of_le h).eqTrans (by ipra_ring : Γ ⊢[PRAAx] one + monus a one ≐ succ (monus a one))
  (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm

omit [Coefficients] in
private theorem prtr_monus_le (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (monus b a) b :=
  le_congr (.eqRefl (monus b a)) ((add_comm (monus b a) a).eqTrans (prtr_add_monus a b h))
    (le_add_right (monus b a) a)

private theorem prtr_coeffPower_zero_one [ModularCoefficients] [UnitalCoefficients]
    (q F R S : PTm n) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffZero q F) one ≐ coeffZero q F :=
  (coeff_power_succ q F R S (coeffZero q F) zero).eqTrans (empty_product q F R S _)

private theorem prtr_jetPower_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0' I D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hID : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] jetPower q F R S N f0' D ≐
      jetMul q F R S N (jetPower q F R S N f0' I) (jetPower q F R S N f0' (monus D I)) :=
  (poly_power_congr q F R S N (.eqRefl f0') (prtr_add_monus I D hID).eqSymm).eqTrans
    (jet_power_add q F R S N f0' I (monus D I) hq hF hR)

private theorem prtr_ramifiedMod_zero_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a I : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haI : Γ ⊢[PRAAx] lt (a * I) N) :
    Γ ⊢[PRAAx] polyRamifiedMod q F R S N f0 I (coeffZero q F) (jetZero q F N) ≐
      jetPower q F R S N f0 I := by
  have pos := le_trans Common.one_le_two hq
  have hN0 := lt_of_le_of_lt (zero_le (a * I)) haI
  have hGI := poly_monic_power q F R S N f0 a I hq hF hR hN0 hf0 haI
  have hred : Γ ⊢[PRAAx] jetScale q F N one (jetPower q F R S N f0 I) ≐
      jetPower q F R S N f0 I :=
    poly_red_of_trunc q F N _ (succ (a * I)) pos hGI.andE₂.andE₁
  unfold polyRamifiedMod
  exact (poly_sub_congr q F N (.eqRefl _) (poly_act_zero_coeff q F R S N (jetZero q F N))).eqTrans
    (poly_sub_zero q F N _ pos hred)

private theorem prtr_towerDecode_congr_G (q F R S N : PTm n) {G G' : PTm n}
    (d f0 a z U0 W C P D s : PTm n) (hG : Γ ⊢[PRAAx] G ≐ G') :
    Γ ⊢[PRAAx] polyTowerDecode q F R S N G d f0 a z U0 W C P D s ≐
      polyTowerDecode q F R S N G' d f0 a z U0 W C P D s := by
  ipra_congr (polyTowerDecode (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) (var 15) : PTm 16)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, .eqRefl d, .eqRefl f0,
      .eqRefl a, .eqRefl z, .eqRefl U0, .eqRefl W, .eqRefl C, .eqRefl P, .eqRefl D, .eqRefl s]

private theorem prtr_towerEncode_congr_G (q F R S N : PTm n) {G G' : PTm n}
    (d f0 a W c m : PTm n) (hG : Γ ⊢[PRAAx] G ≐ G') :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c m ≐
      polyTowerEncode q F R S N G' d f0 a W c m := by
  ipra_congr (polyTowerEncode (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, .eqRefl d, .eqRefl f0,
      .eqRefl a, .eqRefl W, .eqRefl c, .eqRefl m]

private theorem prtr_ramifiedIndet_congr_G (q F R S N : PTm n) {G G' : PTm n}
    (d : PTm n) (hG : Γ ⊢[PRAAx] G ≐ G') :
    Γ ⊢[PRAAx] polyRamifiedIndet q F R S N G d ≐
      polyRamifiedIndet q F R S N G' d := by
  ipra_congr (polyRamifiedIndet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG, .eqRefl d]

theorem poly_ramifiedResProj_mod [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (hD : Γ ⊢[PRAAx] le one D) (hdeg : Γ ⊢[PRAAx] lt (a * D) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyMod q₁ F₁ R₁ S₁ N G (a * D) P) ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P :=
  (poly_ramified_residue_proj φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D I z U0 P
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID).andE₂

theorem poly_ramifiedResProj_mul [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 A B I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyModMul q₁ F₁ R₁ S₁ N G (a * D) A B) ≐
      polyModMul q₂ F₂ R₂ S₂ N G_I (a * I)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I B) := by
  intro G G_I
  let f0' := jetMap φ N x f0
  let G_D := jetPower q₂ F₂ R₂ S₂ N f0' D
  let H := jetPower q₂ F₂ R₂ S₂ N f0' (monus D I)
  have h2d := prtr_le_two_mul_of_add_one (a * D) one N hN
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hDI := lt_of_le_of_lt (prtr_mul_le_mul_left a (monus D I) D (prtr_monus_le I D hID)) hdeg
  have hres := poly_ramified_residue_proj φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D I z U0 A
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID
  have hG := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hmapG_mon := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D)
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG
  have hGD := poly_monic_power q₂ F₂ R₂ S₂ N f0' a D hq₂ hF₂ hR₂ hN0 hf0' hdeg
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hH_mon := poly_monic_power q₂ F₂ R₂ S₂ N f0' a (monus D I) hq₂ hF₂ hR₂ hN0 hf0' hDI
  have hdeg_eq : Γ ⊢[PRAAx] a * D ≐ a * I + a * monus D I :=
    (congrMul (.eqRefl a) (prtr_add_monus I D hID).eqSymm).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] a * (I + monus D I) ≐ a * I + a * monus D I)
  have hfac := prtr_jetPower_factor q₂ F₂ R₂ S₂ N f0' I D hq₂ hF₂ hR₂ hID
  refine (poly_mod_congr q₂ F₂ R₂ S₂ N G_I (a * I)
    ((jet_map_polyModMul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D) A B
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
      (prtr_polyModMul_eq_of_mod_eq q₂ F₂ R₂ S₂ N (jetMap φ N x G) G_D (a * D)
        (jetMap φ N x A) (jetMap φ N x B) hq₂ hF₂ hR₂ hmapG_mon hGD hres.andE₁))).eqTrans ?_
  refine (poly_modMul_of_mul_factor q₂ F₂ R₂ S₂ N G_D G_I H (a * D) (a * I) (a * monus D I)
    (jetMap φ N x A) (jetMap φ N x B) hq₂ hF₂ hR₂ hGD hGI hH_mon.andE₂.andE₁
    hdeg_eq hfac h2d).eqTrans ?_
  exact (poly_modMul_mod_right q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x A) (jetMap φ N x B)
    hq₂ hF₂ hR₂ hGI).eqSymm.eqTrans
    (poly_modMul_mod_left q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x A)
      (polyMod q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x B)) hq₂ hF₂ hR₂ hGI).eqSymm

theorem poly_ramifiedResProj_pow [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 A I m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyModPow q₁ F₁ R₁ S₁ N G (a * D) A m) ≐
      polyModPow q₂ F₂ R₂ S₂ N G_I (a * I)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) m := by
  intro G G_I
  let f0' := jetMap φ N x f0
  let G_D := jetPower q₂ F₂ R₂ S₂ N f0' D
  let H := jetPower q₂ F₂ R₂ S₂ N f0' (monus D I)
  have h2d := prtr_le_two_mul_of_add_one (a * D) one N hN
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hDI := lt_of_le_of_lt (prtr_mul_le_mul_left a (monus D I) D (prtr_monus_le I D hID)) hdeg
  have hres := poly_ramified_residue_proj φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D I z U0 A
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID
  have hG := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hmapG_mon := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D)
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG
  have hGD := poly_monic_power q₂ F₂ R₂ S₂ N f0' a D hq₂ hF₂ hR₂ hN0 hf0' hdeg
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hH_mon := poly_monic_power q₂ F₂ R₂ S₂ N f0' a (monus D I) hq₂ hF₂ hR₂ hN0 hf0' hDI
  have hdeg_eq : Γ ⊢[PRAAx] a * D ≐ a * I + a * monus D I :=
    (congrMul (.eqRefl a) (prtr_add_monus I D hID).eqSymm).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] a * (I + monus D I) ≐ a * I + a * monus D I)
  have hfac := prtr_jetPower_factor q₂ F₂ R₂ S₂ N f0' I D hq₂ hF₂ hR₂ hID
  refine (poly_mod_congr q₂ F₂ R₂ S₂ N G_I (a * I)
    ((jet_map_polyModPow φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D) A m
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
      (prtr_polyModPow_eq_of_mod_eq q₂ F₂ R₂ S₂ N (jetMap φ N x G) G_D (a * D)
        (jetMap φ N x A) m hq₂ hF₂ hR₂ hmapG_mon hGD hres.andE₁))).eqTrans ?_
  refine (poly_modPow_of_mul_factor q₂ F₂ R₂ S₂ N G_D G_I H (a * D) (a * I) (a * monus D I)
    (jetMap φ N x A) m hq₂ hF₂ hR₂ hGD hGI hH_mon.andE₂.andE₁ hdeg_eq hfac h2d).eqTrans ?_
  exact (poly_modPow_mod_arg q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x A) m
    hq₂ hF₂ hR₂ hGI).eqSymm

theorem poly_ramifiedResProj_param_pow_ge [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 I m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hIm : Γ ⊢[PRAAx] le I m)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyModPow q₁ F₁ R₁ S₁ N G (a * D) f0 m) ≐ jetZero q₂ F₂ N := by
  intro G
  let f0' := jetMap φ N x f0
  let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
  have hD := le_trans hI hID
  have h2d := prtr_le_two_mul_of_add_one (a * D) one N hN
  have h2dI := le_trans (prtr_le_two_mul_of_mono a I D hID) h2d
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have haI_ge := le_trans ha (prtr_mul_le_self_left a I hI)
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hpow := poly_ramifiedResProj_pow φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 f0 I m
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID
  have hpow_I_zero : Γ ⊢[PRAAx] polyModPow q₂ F₂ R₂ S₂ N G_I (a * I)
      (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I f0) I ≐ jetZero q₂ F₂ N :=
    (poly_modPow_mod_arg q₂ F₂ R₂ S₂ N G_I (a * I) f0' I hq₂ hF₂ hR₂ hGI).eqTrans
      (poly_modPow_power_self_zero q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hf0' ha hI h2dI)
  exact hpow.eqTrans (prtr_modPow_zero_ge q₂ F₂ R₂ S₂ N G_I (a * I)
    (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I f0) I m
    hq₂ hF₂ hR₂ hGI haI_ge h2dI hpow_I_zero hIm)

private theorem prtr_resProj_encode_le [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W c I m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (_ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hmI : Γ ⊢[PRAAx] le m I) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
    let c' := polyTowerVecMap φ N x I c
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTowerEncode q₁ F₁ R₁ S₁ N G (a * D) f0 a W c m) ≐
      polyTowerEncode q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x f0) a W' c' m := by
  intro G G_I W' c'
  let f0' := jetMap φ N x f0
  let G_D := jetPower q₂ F₂ R₂ S₂ N f0' D
  let H := jetPower q₂ F₂ R₂ S₂ N f0' (monus D I)
  have hD := le_trans hI hID
  have h2d := prtr_le_two_mul_of_add_one (a * D) one N hN
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hDI := lt_of_le_of_lt (prtr_mul_le_mul_left a (monus D I) D (prtr_monus_le I D hID)) hdeg
  have haN : Γ ⊢[PRAAx] le a N :=
    le_trans (prtr_mul_le_self_left a D hD) (le_trans (le_succ_self (a * D)) hdeg)
  have hres := poly_ramified_residue_proj φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D I z U0 W
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID
  have hG := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hmapG_mon := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D)
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG
  have hGD := poly_monic_power q₂ F₂ R₂ S₂ N f0' a D hq₂ hF₂ hR₂ hN0 hf0' hdeg
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hH_mon := poly_monic_power q₂ F₂ R₂ S₂ N f0' a (monus D I) hq₂ hF₂ hR₂ hN0 hf0' hDI
  have hdeg_eq : Γ ⊢[PRAAx] a * D ≐ a * I + a * monus D I :=
    (congrMul (.eqRefl a) (prtr_add_monus I D hID).eqSymm).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] a * (I + monus D I) ≐ a * I + a * monus D I)
  have hfac := prtr_jetPower_factor q₂ F₂ R₂ S₂ N f0' I D hq₂ hF₂ hR₂ hID
  have himp : Γ ⊢[PRAAx] le m I ⟶
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
          (polyTowerEncode q₁ F₁ R₁ S₁ N G (a * D) f0 a W c m) ≐
        polyTowerEncode q₂ F₂ R₂ S₂ N G_I (a * I) f0' a W' c' m := by
    dsimp only [G, G_I, W', c', f0'] at hres hG hmapG_mon hGD hGI hH_mon hfac ⊢
    ipra_induct m using [subst_polyRamifiedResProj, subst_polyTowerEncode,
      subst_polyRamifiedMod, subst_jetPower, subst_jetMap, subst_polyTowerVecMap, PTm.subst_mul]
    · ipra_enter [_h0] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hf0, haI] using
        [subst_polyRamifiedResProj, subst_polyTowerEncode, subst_polyRamifiedMod,
          subst_jetPower, subst_jetMap, subst_polyTowerVecMap, PTm.subst_mul]
      refine (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I
        (poly_towerEncode_zero q₁ F₁ R₁ S₁ N G (a * D) f0 a W c)).eqTrans ?_
      exact (poly_ramifiedResProj_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans
        (poly_towerEncode_zero q₂ F₂ R₂ S₂ N G_I (a * I) f0' a W' c').eqSymm
    · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hz0, hf0, hI, hID,
        hD, h2d, haI, haN, hN, hU0, hres, hG, hmapG_mon, hGD, hGI, hH_mon, hdeg_eq, hfac] using
        [subst_polyRamifiedResProj, subst_polyTowerEncode, subst_polyRamifiedMod,
          subst_jetPower, subst_jetMap, subst_polyTowerVecMap, PTm.subst_mul]
      ipra_enter [hm'] with [ih, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hz0, hf0, hI, hID,
          hD, h2d, haI, haN, hN, hU0, hres, hG, hmapG_mon, hGD, hGI, hH_mon, hdeg_eq, hfac] using
        [subst_polyRamifiedResProj, subst_polyTowerEncode, subst_polyRamifiedMod,
          subst_jetPower, subst_jetMap, subst_polyTowerVecMap, PTm.subst_mul]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, f0₁' := f0, a, D, z, U0, W, c, I]
      let G₁' := polyRamifiedMod q₁' F₁' R₁' S₁' N' f0₁' D' z' U0'
      let f0₂' := jetMap φ N' x' f0₁'
      let G_I' := jetPower q₂' F₂' R₂' S₂' N' f0₂' I'
      let G_D' := jetPower q₂' F₂' R₂' S₂' N' f0₂' D'
      let H' := jetPower q₂' F₂' R₂' S₂' N' f0₂' (monus D' I')
      let W₁' := polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I' W'
      let c₁' := polyTowerVecMap φ N' x' I' c'
      have hm'I : Δ ⊢[PRAAx] lt m' I' := hm'
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      have hemb : Δ ⊢[PRAAx] polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
          (polyTowerEmbed q₁' F₁' R₁' S₁' N' G₁' (a' * D') W' a' (entry c' m')) ≐
          polyTowerEmbed q₂' F₂' R₂' S₂' N' G_I' (a' * I') W₁' a' (entry c₁' m') := by
        dsimp only [polyRamifiedResProj, polyTowerEmbed, W₁']
        refine (poly_mod_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I')
          ((jet_map_polyTowerEmbed φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G₁' (a' * D') W' a'
            (entry c' m') hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG haN).eqTrans
            (prtr_polyCompMod_eq_of_mod_eq q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G₁') G_D'
              (a' * D') (jetMap φ N' x' (entry c' m')) (jetMap φ N' x' W') a'
              hq₂ hF₂ hR₂ hmapG_mon hGD hres.andE₁))).eqTrans ?_
        refine (poly_compMod_of_mul_factor q₂' F₂' R₂' S₂' N' G_D' G_I' H' (a' * D') (a' * I')
          (a' * monus D' I') (jetMap φ N' x' (entry c' m')) (jetMap φ N' x' W') a'
          hq₂ hF₂ hR₂ hGD hGI hH_mon.andE₂.andE₁ hdeg_eq hfac h2d).eqTrans ?_
        exact (poly_compMod_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I')
          (poly_towerVecMap_at φ N' x' I' c' m' hm'I).eqSymm
          (.eqRefl (jetMap φ N' x' W')) (.eqRefl a')).eqTrans
          ((poly_compMod_mod_arg q₂' F₂' R₂' S₂' N' G_I' (a' * I')
            (entry c₁' m') (jetMap φ N' x' W') a' hq₂ hF₂ hR₂ hGI).eqSymm)
      have hfpow : Δ ⊢[PRAAx] polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
          (polyModPow q₁' F₁' R₁' S₁' N' G₁' (a' * D') f0₁' m') ≐
          polyModPow q₂' F₂' R₂' S₂' N' G_I' (a' * I') f0₂' m' :=
        (poly_ramifiedResProj_pow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0' f0₁' I' m'
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
          (poly_modPow_mod_arg q₂' F₂' R₂' S₂' N' G_I' (a' * I') f0₂' m' hq₂ hF₂ hR₂ hGI)
      let embTerm := polyTowerEmbed q₁' F₁' R₁' S₁' N' G₁' (a' * D') W' a' (entry c' m')
      let powTerm := polyModPow q₁' F₁' R₁' S₁' N' G₁' (a' * D') f0₁' m'
      refine (poly_ramifiedResProj_congr φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
        (poly_towerEncode_succ q₁' F₁' R₁' S₁' N' G₁' (a' * D') f0₁' a' W' c' m')).eqTrans ?_
      refine (poly_ramifiedResProj_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
        (polyTowerEncode q₁' F₁' R₁' S₁' N' G₁' (a' * D') f0₁' a' W' c' m')
        (polyModMul q₁' F₁' R₁' S₁' N' G₁' (a' * D') embTerm powTerm)
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans ?_
      refine (jet_add_congr q₂' F₂' N' hprev
        ((poly_ramifiedResProj_mul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
          embTerm powTerm I' hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
          (poly_modMul_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I') hemb hfpow))).eqTrans ?_
      exact (poly_towerEncode_succ q₂' F₂' R₂' S₂' N' G_I' (a' * I') f0₂' a' W₁' c₁' m').eqSymm
  exact himp.impE hmI

private theorem prtr_resProj_encode_ge [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W c I r : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTowerEncode q₁ F₁ R₁ S₁ N G (a * D) f0 a W c (I + r)) ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTowerEncode q₁ F₁ R₁ S₁ N G (a * D) f0 a W c I) := by
  intro G
  have pos₂ := le_trans Common.one_le_two hq₂
  have hD := le_trans hI hID
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  dsimp only [G]
  ipra_induct r using [subst_polyRamifiedResProj, subst_polyTowerEncode,
    subst_polyRamifiedMod, PTm.subst_add, PTm.subst_mul]
  · exact poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I
      (poly_towerEncode_congr q₁ F₁ R₁ S₁ N G (a * D) f0 a (.eqRefl W) (.eqRefl c) (add_zero I))
  · ipra_step [ih] with [pos₂, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hz0, hf0, ha, hI, hID,
      hD, hdeg, haI, hN, hU0, hGI] using
      [subst_polyRamifiedResProj, subst_polyTowerEncode, subst_polyRamifiedMod,
        PTm.subst_add, PTm.subst_mul]
    ipra_scope r' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, f0₁' := f0, a, D, z, U0, W, c, I]
    let G' := polyRamifiedMod q₁' F₁' R₁' S₁' N' f0₁' D' z' U0'
    let f0₂' := jetMap φ N' x' f0₁'
    let G_I' := jetPower q₂' F₂' R₂' S₂' N' f0₂' I'
    have hkill := poly_ramifiedResProj_param_pow_ge φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂'
      x' N' f0₁' a' D' z' U0' I' (I' + r')
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID (le_add_right I' r') hN hU0
    have hterm : Δ ⊢[PRAAx] polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
        (polyModMul q₁' F₁' R₁' S₁' N' G' (a' * D')
          (polyTowerEmbed q₁' F₁' R₁' S₁' N' G' (a' * D') W' a' (entry c' (I' + r')))
          (polyModPow q₁' F₁' R₁' S₁' N' G' (a' * D') f0₁' (I' + r'))) ≐ jetZero q₂' F₂' N' :=
      (poly_ramifiedResProj_mul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0' _ _ I'
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
        ((poly_modMul_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I') (.eqRefl _) hkill).eqTrans
          (poly_modMul_zero_right q₂' F₂' R₂' S₂' N' G_I' (a' * I') _ hq₂ hF₂ hR₂ hGI))
    refine (poly_ramifiedResProj_congr φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
      ((poly_towerEncode_congr q₁' F₁' R₁' S₁' N' G' (a' * D') f0₁' a' (.eqRefl W') (.eqRefl c')
        (add_succ I' r')).eqTrans
        (poly_towerEncode_succ q₁' F₁' R₁' S₁' N' G' (a' * D') f0₁' a' W' c' (I' + r')))).eqTrans ?_
    refine (poly_ramifiedResProj_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' I' _ _
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans ?_
    refine (jet_add_congr q₂' F₂' N' ih hterm).eqTrans ?_
    exact poly_add_zero q₂' F₂' N' _ pos₂
      (poly_red_of_trunc q₂' F₂' N' _ (a' * I') pos₂
        (poly_ramifiedResProj_trunc φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' I' _
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI))

theorem poly_ramifiedResProj_encode [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W c I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
    let c' := polyTowerVecMap φ N x I c
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTowerEncode q₁ F₁ R₁ S₁ N G (a * D) f0 a W c D) ≐
      polyTowerEncode q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x f0) a W' c' I :=
  (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I
    (poly_towerEncode_congr q₁ F₁ R₁ S₁ N _ (a * D) f0 a (.eqRefl W) (.eqRefl c)
      (prtr_add_monus I D hID).eqSymm)).eqTrans
    ((prtr_resProj_encode_ge φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W c I (monus D I)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hN hU0).eqTrans
      (prtr_resProj_encode_le φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W c I I
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hN hU0 (le_refl I)))

private theorem prtr_vecMap_trunc [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N a D I c : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hID : Γ ⊢[PRAAx] le I D)
    (hc : Γ ⊢[PRAAx] polyTowerVecTruncFm q₁ F₁ N a D c) :
    Γ ⊢[PRAAx] polyTowerVecTruncFm q₂ F₂ N a I (polyTowerVecMap φ N x I c) := by
  ipra_enter [hj] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hID, hc] using
    [subst_polyTowerVecTruncFm, subst_polyTrunc, subst_entry, subst_polyTowerVecMap]
  ipra_scope j sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, a, D, I, c]
  have hjD : Δ ⊢[PRAAx] lt j D' := lt_of_lt_of_le hj hID
  have h1 := poly_towerVecMap_at φ N' x' I' c' j hj
  have h2 := poly_towerVecTrunc_at q₁' F₁' N' a' D' c' j hc hjD
  have h3 := jet_map_polyTrunc φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' (entry c' j) a'
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ
  refine (poly_trunc_congr q₂' F₂' N' h1 (.eqRefl a')).eqTrans ?_
  refine (h3.eqSymm.eqTrans (jet_map_congr φ N' x' h2)).eqTrans h1.eqSymm

omit [Coefficients] in
private theorem prtr_vecMap_agree_low (φ : PTm 2) (N x D I v : PTm n)
    (hID : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] polyTowerVecEqFm I (polyTowerVecMap φ N x I v) (polyTowerVecMap φ N x D v) := by
  ipra_enter [hj] with [hID] using [subst_polyTowerVecEqFm, subst_entry, subst_polyTowerVecMap]
  ipra_scope j sh Δ shifting [N, x, D, I, v]
  exact (poly_towerVecMap_at φ N' x' I' v' j hj).eqTrans
    (poly_towerVecMap_at φ N' x' D' v' j (lt_of_lt_of_le hj hID)).eqSymm

private theorem prtr_resProj_W_cong [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W C I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q₁ F₁ N
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D))
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C)) :
    let f0' := jetMap φ N x f0
    let G0 := polyRamifiedMod q₂ F₂ R₂ S₂ N f0' I (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
    let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
    let C' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I C
    Γ ⊢[PRAAx] W' ≐ jetAdd q₂ F₂ N
      (polyRamifiedIndet q₂ F₂ R₂ S₂ N G0 (a * I))
      (polyModMul q₂ F₂ R₂ S₂ N G0 (a * I) f0' C') := by
  intro f0' G0 W' C'
  let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
  have hD := le_trans hI hID
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hG0_eq : Γ ⊢[PRAAx] G0 ≐ G_I :=
    prtr_ramifiedMod_zero_eq q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hf0' haI
  have hG0 := poly_ramifiedMod_monic q₂ F₂ R₂ S₂ N f0' a I (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
    hq₂ hF₂ hR₂ hf0' hI haI (poly_trunc_zero q₂ F₂ N (a * I) (le_trans Common.one_le_two hq₂))
  have hunit_mon : Γ ⊢[PRAAx] jetMap φ N x (polyMonomial q₁ F₁ N one (coeffUnit q₁ F₁ R₁ S₁)) ≐
      polyMonomial q₂ F₂ N one (coeffUnit q₂ F₂ R₂ S₂) := by
    refine (jet_map_polyMonomial φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N one (coeffUnit q₁ F₁ R₁ S₁)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans ?_
    ipra_rw [hφ.andE₂.andE₁] using [subst_polyMonomial]
  have hind : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D)) ≐
      polyRamifiedIndet q₂ F₂ R₂ S₂ N G0 (a * I) := by
    unfold polyRamifiedIndet
    refine (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 _ I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID).eqTrans ?_
    exact (poly_mod_congr q₂ F₂ R₂ S₂ N G_I (a * I) hunit_mon).eqTrans
      (prtr_ramifiedIndet_congr_G q₂ F₂ R₂ S₂ N (a * I) hG0_eq.eqSymm)
  have hmul : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C) ≐
      polyModMul q₂ F₂ R₂ S₂ N G0 (a * I) f0' C' :=
    (poly_ramifiedResProj_mul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 f0 C I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
      ((poly_modMul_mod_left q₂ F₂ R₂ S₂ N G_I (a * I) f0' C' hq₂ hF₂ hR₂ hGI).eqTrans
        (prtr_polyModMul_eq_of_mod_eq q₂ F₂ R₂ S₂ N G_I G0 (a * I) f0' C'
          hq₂ hF₂ hR₂ hGI hG0 hG0_eq.eqSymm))
  refine (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I hW_cong).eqTrans ?_
  exact (poly_ramifiedResProj_add φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I _ _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans (jet_add_congr q₂ F₂ N hind hmul)

theorem poly_ramifiedResProj_decode [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q₁ F₁ R₁ S₁ z k ≐ coeffZero q₁ F₁)
    (hW : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q₁ F₁ N
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D))
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let f0' := jetMap φ N x f0
    let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
    let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
    let C' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I C
    let Pres := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P
    Γ ⊢[PRAAx] polyTowerVecEqFm I
      (polyTowerDecode q₂ F₂ R₂ S₂ N G_I (a * I) f0' a (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
        W' C' Pres I one)
      (polyTowerVecMap φ N x D
        (polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P D k)) := by
  intro G f0' G_I W' C' Pres
  have pos₂ := le_trans Common.one_le_two hq₂
  have hD := le_trans hI hID
  have hN1 := prtr_le_two_mul_one_of_succ (a * D) a N hN
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN1
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hN_I : Γ ⊢[PRAAx] le (two * (a * I) + succ a) N :=
    le_trans (Common.add_le_add (prtr_le_two_mul_of_mono a I D hID) (le_refl (succ a))) hN
  have hG := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI
  let G0 := polyRamifiedMod q₂ F₂ R₂ S₂ N f0' I (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
  have hG0_eq : Γ ⊢[PRAAx] G0 ≐ G_I :=
    prtr_ramifiedMod_zero_eq q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hf0' haI
  have hU0' : Γ ⊢[PRAAx] polyTrunc q₂ F₂ N (jetZero q₂ F₂ N) (a * I) ≐ jetZero q₂ F₂ N :=
    poly_trunc_zero q₂ F₂ N (a * I) pos₂
  have hG0 := poly_ramifiedMod_monic q₂ F₂ R₂ S₂ N f0' a I (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
    hq₂ hF₂ hR₂ hf0' hI haI hU0'
  have hz' := prtr_coeffPower_zero_one (Γ := Γ) q₂ F₂ R₂ S₂
  have hW' := poly_ramifiedResProj_trunc φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I W
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI
  have hC' := poly_ramifiedResProj_trunc φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I C
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI
  have hW'_cong := prtr_resProj_W_cong φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W C I
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hI hID hN1 hU0 hW_cong
  let v := polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P D k
  let v_mapI := polyTowerVecMap φ N x I v
  let v_res0 := polyTowerDecode q₂ F₂ R₂ S₂ N G0 (a * I) f0' a (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
    W' C' Pres I one
  let v_res := polyTowerDecode q₂ F₂ R₂ S₂ N G_I (a * I) f0' a (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
    W' C' Pres I one
  have hv_tr := (poly_towerDecode_digits_trunc q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P D k
    hq₁ hF₁ hR₁ hG hf0).andE₁
  have hv_mapI_tr := prtr_vecMap_trunc φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N a D I v
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hID hv_tr
  have hv_res0_tr := (poly_towerDecode_digits_trunc q₂ F₂ R₂ S₂ N G0 (a * I) f0' a
    (coeffZero q₂ F₂) (jetZero q₂ F₂ N) W' C' Pres I one hq₂ hF₂ hR₂ hG0 hf0').andE₁
  have henc_dec1 := poly_towerEncode_decode q₁ F₁ R₁ S₁ N f0 a z k U0 W C P D
    hq₁ hF₁ hR₁ hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc_dec2 := poly_towerEncode_decode q₂ F₂ R₂ S₂ N f0' a (coeffZero q₂ F₂) one
    (jetZero q₂ F₂ N) W' C' Pres I hq₂ hF₂ hR₂ hf0' ha hI hU0' hN_I hz' hW' hC' hW'_cong
  have hPres_tr := poly_ramifiedResProj_trunc φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I P
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI
  have hL : Γ ⊢[PRAAx] polyTowerEncode q₂ F₂ R₂ S₂ N G0 (a * I) f0' a W' v_res0 I ≐ Pres :=
    henc_dec2.eqTrans (poly_mod_eq_self_of_trunc q₂ F₂ R₂ S₂ N G0 (a * I) Pres hq₂ hF₂ hR₂ hG0 hPres_tr)
  have hR' : Γ ⊢[PRAAx] polyTowerEncode q₂ F₂ R₂ S₂ N G0 (a * I) f0' a W' v_mapI I ≐ Pres :=
    (prtr_towerEncode_congr_G q₂ F₂ R₂ S₂ N (a * I) f0' a W' v_mapI I hG0_eq).eqTrans
      ((poly_ramifiedResProj_encode φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W v I
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hN1 hU0).eqSymm.eqTrans
        ((poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I henc_dec1).eqTrans
          (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P I
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID)))
  have heq0 := poly_towerEncode_injective q₂ F₂ R₂ S₂ N f0' a (coeffZero q₂ F₂) one
    (jetZero q₂ F₂ N) W' C' v_res0 v_mapI I
    hq₂ hF₂ hR₂ hf0' ha hI hU0' hN_I hz' hW' hC' hW'_cong hv_res0_tr hv_mapI_tr (hL.eqTrans hR'.eqSymm)
  have hdec_G : Γ ⊢[PRAAx] v_res ≐ v_res0 :=
    prtr_towerDecode_congr_G q₂ F₂ R₂ S₂ N (a * I) f0' a (coeffZero q₂ F₂) (jetZero q₂ F₂ N)
      W' C' Pres I one hG0_eq.eqSymm
  have hlow := prtr_vecMap_agree_low φ N x D I v hID
  exact prtr_vecEq_trans I _ _ _ (prtr_vecEq_of_eq I hdec_G) (prtr_vecEq_trans I _ _ _ heq0 hlow)

theorem poly_ramifiedResProj_coords_of_eq [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 P2 I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q₁ F₁ R₁ S₁ z k ≐ coeffZero q₁ F₁)
    (hW : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q₁ F₁ N
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D))
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C))
    (hP : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P1 ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P2) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyTowerVecEqFm I
      (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P1 D k))
      (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P2 D k)) := by
  intro G
  let f0' := jetMap φ N x f0
  let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
  let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
  let C' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I C
  have hd1 := poly_ramifiedResProj_decode φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 I
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hU0 hN hz hW hC hW_cong
  have hd2 := poly_ramifiedResProj_decode φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P2 I
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hU0 hN hz hW hC hW_cong
  have hdec_eq := poly_towerDecode_congr q₂ F₂ R₂ S₂ N G_I (a * I) f0' a (coeffZero q₂ F₂) I
    (.eqRefl (jetZero q₂ F₂ N)) (.eqRefl W') (.eqRefl C') hP (.eqRefl one)
  exact prtr_vecEq_trans I _ _ _ (prtr_vecEq_symm I _ _ hd1)
    (prtr_vecEq_trans I _ _ _ (prtr_vecEq_of_eq I hdec_eq) hd2)

theorem poly_ramifiedResProj_eq_of_coords [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 P2 I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q₁ F₁ R₁ S₁ z k ≐ coeffZero q₁ F₁)
    (hW : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q₁ F₁ N
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D))
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C))
    (hcoords : Γ ⊢[PRAAx] polyTowerVecEqFm I
      (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N
        (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 a z U0 W C P1 D k))
      (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N
        (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 a z U0 W C P2 D k))) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P1 ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P2 := by
  have hD := le_trans hI hID
  have hN1 := prtr_le_two_mul_one_of_succ (a * D) a N hN
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN1
  let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
  let f0' := jetMap φ N x f0
  let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
  let W' := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I W
  let v1 := polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P2 D k
  have henc1 := poly_towerEncode_decode q₁ F₁ R₁ S₁ N f0 a z k U0 W C P1 D
    hq₁ hF₁ hR₁ hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc2 := poly_towerEncode_decode q₁ F₁ R₁ S₁ N f0 a z k U0 W C P2 D
    hq₁ hF₁ hR₁ hf0 ha hD hU0 hN hz hW hC hW_cong
  have hL : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P1 ≐
      polyTowerEncode q₂ F₂ R₂ S₂ N G_I (a * I) f0' a W' (polyTowerVecMap φ N x I v1) I :=
    (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P1 I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID).eqSymm.eqTrans
      ((poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I henc1.eqSymm).eqTrans
        (poly_ramifiedResProj_encode φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W v1 I
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hN1 hU0))
  have hR' : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P2 ≐
      polyTowerEncode q₂ F₂ R₂ S₂ N G_I (a * I) f0' a W' (polyTowerVecMap φ N x I v2) I :=
    (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P2 I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID).eqSymm.eqTrans
      ((poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I henc2.eqSymm).eqTrans
        (poly_ramifiedResProj_encode φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 W v2 I
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID hN1 hU0))
  have hlow1 := prtr_vecMap_agree_low φ N x D I v1 hID
  have hlow2 := prtr_vecMap_agree_low φ N x D I v2 hID
  have heq_I : Γ ⊢[PRAAx] polyTowerVecEqFm I
      (polyTowerVecMap φ N x I v1) (polyTowerVecMap φ N x I v2) :=
    prtr_vecEq_trans I _ _ _ hlow1 (prtr_vecEq_trans I _ _ _ hcoords (prtr_vecEq_symm I _ _ hlow2))
  exact hL.eqTrans
    ((poly_towerEncode_congr_entries q₂ F₂ R₂ S₂ N G_I (a * I) f0' a W'
      (polyTowerVecMap φ N x I v1) (polyTowerVecMap φ N x I v2) I I (le_refl I) heq_I).eqTrans
      hR'.eqSymm)

theorem poly_ramifiedResProj_eq_iff_coords [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 P2 I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q₁ F₁ R₁ S₁ z k ≐ coeffZero q₁ F₁)
    (hW : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q₁ F₁ N
      (polyRamifiedIndet q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D))
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] Fm.iff
      (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P1 ≐
        polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P2)
      (polyTowerVecEqFm I
        (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P1 D k))
        (polyTowerVecMap φ N x D (polyTowerDecode q₁ F₁ R₁ S₁ N G (a * D) f0 a z U0 W C P2 D k))) :=
  .iffI
    (.impI (poly_ramifiedResProj_coords_of_eq φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 P2 I
      hq₁.wk hF₁.wk hR₁.wk hq₂.wk hF₂.wk hR₂.wk hφ.wk hz0.wk hf0.wk ha.wk hI.wk hID.wk
      hU0.wk hN.wk hz.wk hW.wk hC.wk hW_cong.wk Prf.hyp0))
    (.impI (poly_ramifiedResProj_eq_of_coords φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z k U0 W C P1 P2 I
      hq₁.wk hF₁.wk hR₁.wk hq₂.wk hF₂.wk hR₂.wk hφ.wk hz0.wk hf0.wk ha.wk hI.wk hID.wk
      hU0.wk hN.wk hz.wk hW.wk hC.wk hW_cong.wk Prf.hyp0))

theorem poly_ramifiedResProj_eq_of_mul_pow [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P1 P2 I Q : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hdiff : Γ ⊢[PRAAx] polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) P1 ≐
      jetAdd q₁ F₁ N
        (polyMod q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) P2)
        (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D)
          (polyModPow q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 I) Q)) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P1 ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I P2 := by
  have pos₂ := le_trans Common.one_le_two hq₂
  have hD := le_trans hI hID
  have hdeg := prtr_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtr_mul_le_mul_left a I D hID) hdeg
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  have hkill := poly_ramifiedResProj_param_pow_ge φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 I I
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 ha hI hID (le_refl I) hN hU0
  have hterm : Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
      (polyModMul q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D)
        (polyModPow q₁ F₁ R₁ S₁ N (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) f0 I) Q) ≐
      jetZero q₂ F₂ N :=
    (poly_ramifiedResProj_mul φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 _ Q I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
      ((poly_modMul_congr q₂ F₂ R₂ S₂ N _ (a * I) hkill (.eqRefl _)).eqTrans
        (poly_modMul_zero_left q₂ F₂ R₂ S₂ N _ (a * I) _ hq₂ hF₂ hR₂ hGI))
  refine (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P1 I
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID).eqSymm.eqTrans ?_
  refine (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I hdiff).eqTrans ?_
  refine (poly_ramifiedResProj_add φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I _ _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans ?_
  refine (jet_add_congr q₂ F₂ N
    (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 P2 I
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID) hterm).eqTrans ?_
  exact poly_add_zero q₂ F₂ N _ pos₂
    (poly_red_of_trunc q₂ F₂ N _ (a * I) pos₂
      (poly_ramifiedResProj_trunc φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I P2
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI))

/-! ## Section 3: Ideal Nilpotence, Unit Lifting, Nakayama & Hensel Lift in `A` -/

private def polyRamifiedIdealWitnessData (q F R S N G d f0 z A B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT (pairT d f0) (pairT z (pairT A B))))
omit [Coefficients] in
ipra_subst polyRamifiedIdealWitnessData

private def polyRamifiedIdealWitnessStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT L
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyRamifiedIdealWitnessStep : PTm 3 :=
  let L := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let d_f0 := fstT (sndT R1)
  let z_AB := sndT (sndT R1)
  let AB := sndT z_AB
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT d_f0
  let f0 := sndT d_f0
  let z := fstT z_AB
  let A := fstT AB
  let B := sndT AB
  let Qm := var 1
  let M := jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N G d f0 B)
  let rem := polyModMul q F R S N G d (polyModPow q F R S N G d f0 (var 0)) (polyModPow q F R S N G d B (var 0))
  jetAdd q F N (polyModMul q F R S N G d Qm M) (polyModMul q F R S N G d A rem)

/-- Constructive quotient witness `Q_m` in `(z·A + f0·B)^m ≡ z·Q_m + f0^m · B^m (mod G, T^N)`. -/
def polyRamifiedIdealWitness (q F R S N G d f0 z A B m : PTm n) : PTm n :=
  ap2 (rec2 polyRamifiedIdealWitnessStart polyRamifiedIdealWitnessStep) m
    (polyRamifiedIdealWitnessData q F R S N G d f0 z A B)
omit [Coefficients] in
ipra_subst polyRamifiedIdealWitness [subst_ap2, subst_polyRamifiedIdealWitnessData]

theorem poly_ramifiedIdealWitness_congr (q F R S N G d f0 z : PTm n) {A A' B B' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyRamifiedIdealWitness q F R S N G d f0 z A B m ≐
      polyRamifiedIdealWitness q F R S N G d f0 z A' B' m' := by
  ipra_congr (polyRamifiedIdealWitness (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G,
      .eqRefl d, .eqRefl f0, .eqRefl z, hA, hB, hm]

theorem poly_ramifiedIdealWitness_zero (q F R S N G d f0 z A B : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedIdealWitness q F R S N G d f0 z A B zero ≐ jetZero q F N := by
  refine (rec2_zero polyRamifiedIdealWitnessStart polyRamifiedIdealWitnessStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyRamifiedIdealWitnessStart
    (polyRamifiedIdealWitnessData q F R S N G d f0 z A B) ≐ _
  ipra_eval [inst1, polyRamifiedIdealWitnessStart, polyRamifiedIdealWitnessData, subst_jetZero]

theorem poly_ramifiedIdealWitness_succ (q F R S N G d f0 z A B m : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedIdealWitness q F R S N G d f0 z A B (succ m) ≐
      jetAdd q F N
        (polyModMul q F R S N G d (polyRamifiedIdealWitness q F R S N G d f0 z A B m)
          (jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N G d f0 B)))
        (polyModMul q F R S N G d A
          (polyModMul q F R S N G d (polyModPow q F R S N G d f0 m) (polyModPow q F R S N G d B m))) := by
  refine (rec2_succ polyRamifiedIdealWitnessStart polyRamifiedIdealWitnessStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyRamifiedIdealWitnessStep m
    (polyRamifiedIdealWitness q F R S N G d f0 z A B m)
    (polyRamifiedIdealWitnessData q F R S N G d f0 z A B) ≐ _
  ipra_eval [polyRamifiedIdealWitnessStep, polyRamifiedIdealWitnessData,
    subst_jetAdd, subst_polyModMul, subst_jetAct, subst_polyModPow]

theorem poly_ramifiedIdealWitness_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 z A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedIdealWitness q F R S N G d f0 z A B m) d ≐
      polyRamifiedIdealWitness q F R S N G d f0 z A B m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_ramifiedIdealWitness_congr q F R S N G d f0 z (.eqRefl A) (.eqRefl B) hz).eqTrans
        (poly_ramifiedIdealWitness_zero q F R S N G d f0 z A B)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_ramifiedIdealWitness_congr q F R S N G d f0 z (.eqRefl A) (.eqRefl B) hz).eqTrans
        (poly_ramifiedIdealWitness_zero q F R S N G d f0 z A B)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_ramifiedIdealWitness_congr q F R S N G d f0 z (.eqRefl A) (.eqRefl B) hs).eqTrans
        (poly_ramifiedIdealWitness_succ q F R S N G d f0 z A B (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_add q F N _ _ d pos
      (poly_modMul_trunc q F R S N G d _ _ hq hF hR hG)
      (poly_modMul_trunc q F R S N G d _ _ hq hF hR hG)).eqTrans
      ((poly_ramifiedIdealWitness_congr q F R S N G d f0 z (.eqRefl A) (.eqRefl B) hs).eqTrans
        (poly_ramifiedIdealWitness_succ q F R S N G d f0 z A B (pred m))).eqSymm

theorem poly_ramified_ideal_pow_split [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 z A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    let M := jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N G d f0 B)
    let Q := polyRamifiedIdealWitness q F R S N G d f0 z A B m
    Γ ⊢[PRAAx] polyModPow q F R S N G d M m ≐
      jetAdd q F N (jetAct q F R S N z Q)
        (polyModMul q F R S N G d (polyModPow q F R S N G d f0 m) (polyModPow q F R S N G d B m)) := by
  intro M Q
  dsimp only [M, Q]
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_jetAdd, subst_jetAct, subst_polyModMul,
    subst_polyRamifiedIdealWitness]
  · refine (poly_modPow_zero_of_one q F R S N G d M hq hF hR hG hd).eqTrans ?_
    refine (poly_zero_add q F N (jetUnit q F R S N) pos (prtr_unit_red q F R S N hq hF hR)).eqSymm.eqTrans ?_
    refine jet_add_congr q F N ?_ ?_
    · exact ((jet_act_congr q F R S N (.eqRefl z)
        (poly_ramifiedIdealWitness_zero q F R S N G d f0 z A B)).eqTrans
        (poly_act_zero_poly q F R S N z pos)).eqSymm
    · exact ((poly_modMul_congr q F R S N G d
        (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)
        (poly_modPow_zero_of_one q F R S N G d B hq hF hR hG hd)).eqTrans
        ((poly_modMul_unit_left q F R S N G d (jetUnit q F R S N) hq hF hR hG hd).eqTrans
          (poly_mod_unit q F R S N G d hq hF hR hG hd))).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d] using
      [subst_polyModPow, subst_jetAdd, subst_jetAct, subst_polyModMul,
        subst_polyRamifiedIdealWitness]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, z, A, B]
    let Qm := polyRamifiedIdealWitness q' F' R' S' N' G' d' f0' z' A' B' m'
    let M' := jetAdd q' F' N' (jetAct q' F' R' S' N' z' A') (polyModMul q' F' R' S' N' G' d' f0' B')
    let rem := polyModMul q' F' R' S' N' G' d'
      (polyModPow q' F' R' S' N' G' d' f0' m') (polyModPow q' F' R' S' N' G' d' B' m')
    have hrem_assoc : Δ ⊢[PRAAx]
        polyModMul q' F' R' S' N' G' d' rem (polyModMul q' F' R' S' N' G' d' f0' B') ≐
        polyModMul q' F' R' S' N' G' d'
          (polyModPow q' F' R' S' N' G' d' f0' (succ m'))
          (polyModPow q' F' R' S' N' G' d' B' (succ m')) := by
      have hmid : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B' m')
            (polyModMul q' F' R' S' N' G' d' f0' B') ≐
          polyModMul q' F' R' S' N' G' d' f0' (polyModPow q' F' R' S' N' G' d' B' (succ m')) :=
        (poly_modMul_assoc q' F' R' S' N' G' d' _ f0' B' hq hF hR hG h2d).eqSymm.eqTrans
          ((poly_modMul_congr q' F' R' S' N' G' d'
            (poly_modMul_comm q' F' R' S' N' G' d' _ f0' hq hF) (.eqRefl B')).eqTrans
            ((poly_modMul_assoc q' F' R' S' N' G' d' f0' _ B' hq hF hR hG h2d).eqTrans
              (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl f0')
                (poly_modPow_succ q' F' R' S' N' G' d' B' m').eqSymm)))
      refine (poly_modMul_assoc q' F' R' S' N' G' d' _ _ _ hq hF hR hG h2d).eqTrans ?_
      refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _) hmid).eqTrans ?_
      refine (poly_modMul_assoc q' F' R' S' N' G' d' _ f0' _ hq hF hR hG h2d).eqSymm.eqTrans ?_
      exact poly_modMul_congr q' F' R' S' N' G' d'
        (poly_modPow_succ q' F' R' S' N' G' d' f0' m').eqSymm (.eqRefl _)
    have hremM : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' rem M' ≐
        jetAdd q' F' N'
          (jetAct q' F' R' S' N' z' (polyModMul q' F' R' S' N' G' d' A' rem))
          (polyModMul q' F' R' S' N' G' d'
            (polyModPow q' F' R' S' N' G' d' f0' (succ m'))
            (polyModPow q' F' R' S' N' G' d' B' (succ m'))) :=
      (poly_modMul_add_right q' F' R' S' N' G' d' rem _ _ hq hF hR hG).eqTrans
        (jet_add_congr q' F' N'
          ((poly_modMul_comm q' F' R' S' N' G' d' rem (jetAct q' F' R' S' N' z' A') hq hF).eqTrans
            (poly_modMul_act_left q' F' R' S' N' G' d' z' A' rem hq hF hR hG))
          hrem_assoc)
    refine (poly_modPow_succ q' F' R' S' N' G' d' M' m').eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl M')).eqTrans ?_
    refine (poly_modMul_add_left q' F' R' S' N' G' d' (jetAct q' F' R' S' N' z' Qm) rem M'
      hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q' F' N'
      (poly_modMul_act_left q' F' R' S' N' G' d' z' Qm M' hq hF hR hG) hremM).eqTrans ?_
    refine (jet_add_assoc q' F' N' _ _ _ pos).eqSymm.eqTrans ?_
    exact jet_add_congr q' F' N'
      ((poly_act_add_poly q' F' R' S' N' z' _ _ pos).eqSymm.eqTrans
        (jet_act_congr q' F' R' S' N' (.eqRefl z')
          (poly_ramifiedIdealWitness_succ q' F' R' S' N' G' d' f0' z' A' B' m').eqSymm))
      (.eqRefl _)

theorem poly_ramified_ideal_pow_D [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 M A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hM : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) M ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N
          (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 B))) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let W := jetAdd q F N (polyRamifiedIdealWitness q F R S N G d f0 z A B D)
      (polyModMul q F R S N G d U0 (polyModPow q F R S N G d B D))
    Γ ⊢[PRAAx] polyModPow q F R S N G d M D ≐ jetAct q F R S N z W := by
  intro G d W
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let M0 := jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N G d f0 B)
  have hcongr_M : Γ ⊢[PRAAx] polyModPow q F R S N G d M D ≐
      polyModPow q F R S N G d M0 D :=
    (poly_modPow_mod_arg q F R S N G d M D hq hF hR hG).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N G d hM (.eqRefl D)).eqTrans
        (poly_modPow_mod_arg q F R S N G d M0 D hq hF hR hG))
  have hsplit := poly_ramified_ideal_pow_split q F R S N G d f0 z A B D hq hF hR hG hd h2d
  have htop := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN
  exact hcongr_M.eqTrans (hsplit.eqTrans
    (jet_add_congr q F N (.eqRefl _)
      ((poly_modMul_congr q F R S N G d htop (.eqRefl _)).eqTrans
        (poly_modMul_act_left q F R S N G d z U0 _ hq hF hR hG)) |>.eqTrans
      (poly_act_add_poly q F R S N z _ _ pos).eqSymm))

theorem poly_ramified_ideal_nilpotent [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 M A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hM : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) M ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N
          (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 B))) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) M (D * k) ≐ jetZero q F N := by
  intro G
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hpowD := poly_ramified_ideal_pow_D q F R S N f0 a D z U0 M A B
    hq hF hR hf0 ha hD hU0 hN hM
  refine (prtr_modPow_mul_exp q F R S N G d M D k hq hF hR hG hd h2d).eqTrans ?_
  refine (poly_modPow_congr q F R S N G d hpowD (.eqRefl k)).eqTrans ?_
  refine (poly_modPow_act q F R S N G d z _ k hq hF hR hG hd).eqTrans ?_
  exact (jet_act_congr q F R S N hz (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _)

private def polyRamifiedTailEncodeData (q F R S N G d f0 a W c : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d f0)))
        (pairT (pairT a W) c)
omit [Coefficients] in
ipra_subst polyRamifiedTailEncodeData

private def polyRamifiedTailEncodeStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let ng := fstT (sndT L)
  jetZero (fstT qF) (sndT qF) (fstT ng)

private def polyRamifiedTailEncodeStep : PTm 3 :=
  let L := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let ng := fstT (sndT L)
  let df0 := sndT (sndT L)
  let aW := fstT R1
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let f0 := sndT df0
  let a := fstT aW
  let W := sndT aW
  let c := sndT R1
  let term := polyModMul q F R S N G d
    (polyTowerEmbed q F R S N G d W a (entry c (succ (var 0))))
    (polyModPow q F R S N G d f0 (var 0))
  polyMod q F R S N G d (jetAdd q F N (var 1) term)

/-- Shifted tail encoding `∑_{r < m} ι_E(c_{r+1}) · f0^r (mod G, T^N)`. -/
def polyRamifiedTailEncode (q F R S N G d f0 a W c m : PTm n) : PTm n :=
  ap2 (rec2 polyRamifiedTailEncodeStart polyRamifiedTailEncodeStep) m
    (polyRamifiedTailEncodeData q F R S N G d f0 a W c)
omit [Coefficients] in
ipra_subst polyRamifiedTailEncode [subst_ap2, subst_polyRamifiedTailEncodeData]

theorem poly_ramifiedTailEncode_congr (q F R S N G d f0 a : PTm n) {W W' c c' m m' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hc : Γ ⊢[PRAAx] c ≐ c') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyRamifiedTailEncode q F R S N G d f0 a W c m ≐
      polyRamifiedTailEncode q F R S N G d f0 a W' c' m' := by
  ipra_congr (polyRamifiedTailEncode (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G,
      .eqRefl d, .eqRefl f0, .eqRefl a, hW, hc, hm]

theorem poly_ramifiedTailEncode_zero (q F R S N G d f0 a W c : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedTailEncode q F R S N G d f0 a W c zero ≐ jetZero q F N := by
  refine (rec2_zero polyRamifiedTailEncodeStart polyRamifiedTailEncodeStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyRamifiedTailEncodeStart
    (polyRamifiedTailEncodeData q F R S N G d f0 a W c) ≐ _
  ipra_eval [inst1, polyRamifiedTailEncodeStart, polyRamifiedTailEncodeData, subst_jetZero]

theorem poly_ramifiedTailEncode_succ (q F R S N G d f0 a W c m : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedTailEncode q F R S N G d f0 a W c (succ m) ≐
      polyMod q F R S N G d (jetAdd q F N
        (polyRamifiedTailEncode q F R S N G d f0 a W c m)
        (polyModMul q F R S N G d
          (polyTowerEmbed q F R S N G d W a (entry c (succ m)))
          (polyModPow q F R S N G d f0 m))) := by
  refine (rec2_succ polyRamifiedTailEncodeStart polyRamifiedTailEncodeStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyRamifiedTailEncodeStep m
    (polyRamifiedTailEncode q F R S N G d f0 a W c m)
    (polyRamifiedTailEncodeData q F R S N G d f0 a W c) ≐ _
  ipra_eval [polyRamifiedTailEncodeStep, polyRamifiedTailEncodeData,
    subst_polyMod, subst_jetAdd, subst_polyModMul, subst_polyTowerEmbed,
    subst_entry, PTm.subst_succ, subst_polyModPow]

theorem poly_ramifiedTailEncode_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedTailEncode q F R S N G d f0 a W c m) d ≐
      polyRamifiedTailEncode q F R S N G d f0 a W c m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_ramifiedTailEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) hz).eqTrans
        (poly_ramifiedTailEncode_zero q F R S N G d f0 a W c)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_ramifiedTailEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) hz).eqTrans
        (poly_ramifiedTailEncode_zero q F R S N G d f0 a W c)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_ramifiedTailEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) hs).eqTrans
        (poly_ramifiedTailEncode_succ q F R S N G d f0 a W c (pred m))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_ramifiedTailEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) hs).eqTrans
        (poly_ramifiedTailEncode_succ q F R S N G d f0 a W c (pred m))).eqSymm

private theorem prtr_towerEncode_split_loop [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c (succ m) ≐
      jetAdd q F N
        (polyTowerEmbed q F R S N G d W a (entry c zero))
        (polyModMul q F R S N G d f0 (polyRamifiedTailEncode q F R S N G d f0 a W c m)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyTowerEncode, subst_polyRamifiedTailEncode,
    subst_jetAdd, subst_polyModMul, PTm.subst_succ]
  · have hL : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c (succ zero) ≐
        polyTowerEmbed q F R S N G d W a (entry c zero) :=
      (poly_towerEncode_succ q F R S N G d f0 a W c zero).eqTrans
        ((jet_add_congr q F N (poly_towerEncode_zero q F R S N G d f0 a W c)
          ((poly_modMul_congr q F R S N G d (.eqRefl _)
            (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)).eqTrans
            ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqTrans
              (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
                (poly_compMod_trunc q F R S N G d _ W a hq hF hR hG))))).eqTrans
          (poly_zero_add q F N _ pos
            (poly_red_of_trunc q F N _ d pos (poly_compMod_trunc q F R S N G d _ W a hq hF hR hG))))
    have hR' : Γ ⊢[PRAAx] jetAdd q F N
          (polyTowerEmbed q F R S N G d W a (entry c zero))
          (polyModMul q F R S N G d f0 (polyRamifiedTailEncode q F R S N G d f0 a W c zero)) ≐
        polyTowerEmbed q F R S N G d W a (entry c zero) :=
      (jet_add_congr q F N (.eqRefl _)
        ((poly_modMul_congr q F R S N G d (.eqRefl f0)
          (poly_ramifiedTailEncode_zero q F R S N G d f0 a W c)).eqTrans
          (poly_modMul_zero_right q F R S N G d f0 hq hF hR hG))).eqTrans
        (poly_add_zero q F N _ pos
          (poly_red_of_trunc q F N _ d pos (poly_compMod_trunc q F R S N G d _ W a hq hF hR hG)))
    exact hL.eqTrans hR'.eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d] using
      [subst_polyTowerEncode, subst_polyRamifiedTailEncode, subst_jetAdd, subst_polyModMul, PTm.subst_succ]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c]
    let e0 := polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' zero)
    let em := polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' (succ m'))
    let t_m := polyRamifiedTailEncode q' F' R' S' N' G' d' f0' a' W' c' m'
    let fm := polyModPow q' F' R' S' N' G' d' f0' m'
    let step_term := polyModMul q' F' R' S' N' G' d' em fm
    have hswap : Δ ⊢[PRAAx]
        polyModMul q' F' R' S' N' G' d' em (polyModPow q' F' R' S' N' G' d' f0' (succ m')) ≐
        polyModMul q' F' R' S' N' G' d' f0' step_term :=
      (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl em)
        ((poly_modPow_succ q' F' R' S' N' G' d' f0' m').eqTrans
          (poly_modMul_comm q' F' R' S' N' G' d' fm f0' hq hF))).eqTrans
        ((poly_modMul_assoc q' F' R' S' N' G' d' em f0' fm hq hF hR hG h2d).eqSymm.eqTrans
          ((poly_modMul_congr q' F' R' S' N' G' d'
            (poly_modMul_comm q' F' R' S' N' G' d' em f0' hq hF) (.eqRefl fm)).eqTrans
            (poly_modMul_assoc q' F' R' S' N' G' d' f0' em fm hq hF hR hG h2d)))
    have htail : Δ ⊢[PRAAx] jetAdd q' F' N' (polyModMul q' F' R' S' N' G' d' f0' t_m)
          (polyModMul q' F' R' S' N' G' d' f0' step_term) ≐
        polyModMul q' F' R' S' N' G' d' f0' (polyRamifiedTailEncode q' F' R' S' N' G' d' f0' a' W' c' (succ m')) :=
      (poly_modMul_add_right q' F' R' S' N' G' d' f0' t_m step_term hq hF hR hG).eqSymm.eqTrans
        ((poly_modMul_mod_right q' F' R' S' N' G' d' f0' (jetAdd q' F' N' t_m step_term)
          hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl f0')
            (poly_ramifiedTailEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m').eqSymm))
    have hRHS_tr : Δ ⊢[PRAAx] polyTrunc q' F' N'
        (jetAdd q' F' N' e0
          (polyModMul q' F' R' S' N' G' d' f0' (polyRamifiedTailEncode q' F' R' S' N' G' d' f0' a' W' c' (succ m'))))
        d' ≐
        jetAdd q' F' N' e0
          (polyModMul q' F' R' S' N' G' d' f0' (polyRamifiedTailEncode q' F' R' S' N' G' d' f0' a' W' c' (succ m'))) :=
      poly_trunc_add q' F' N' _ _ d' pos
        (poly_compMod_trunc q' F' R' S' N' G' d' _ W' a' hq hF hR hG)
        (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)
    refine (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' (succ m')).eqTrans ?_
    exact (jet_add_congr q' F' N' ih hswap).eqTrans
      ((jet_add_assoc q' F' N' e0 _ _ pos).eqTrans (jet_add_congr q' F' N' (.eqRefl e0) htail))

theorem poly_towerEncode_split_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W c D ≐
      jetAdd q F N
        (polyTowerEmbed q F R S N G d W a (entry c zero))
        (polyModMul q F R S N G d f0 (polyRamifiedTailEncode q F R S N G d f0 a W c (pred D))) :=
  (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) (prtr_succ_pred D hD).eqSymm).eqTrans
    (prtr_towerEncode_split_loop q F R S N G d f0 a W c (pred D) hq hF hR hG hd h2d)

theorem poly_ramified_nilpotent_of_coord0 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 W C P A0 : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hP0 : Γ ⊢[PRAAx] entry (polyTowerDecode q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 a z U0 W C P D k) zero ≐
      jetAct q F R S N z A0) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) P (D * k) ≐ jetZero q F N := by
  intro G
  let d := a * D
  have haD := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let v := polyTowerDecode q F R S N G d f0 a z U0 W C P D k
  let tail := polyRamifiedTailEncode q F R S N G d f0 a W v (pred D)
  have hP_split : Γ ⊢[PRAAx] polyMod q F R S N G d P ≐
      polyMod q F R S N G d (jetAdd q F N
        (jetAct q F R S N z (polyTowerEmbed q F R S N G d W a A0))
        (polyModMul q F R S N G d f0 tail)) := by
    have henc := poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
      hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
    have hsp := poly_towerEncode_split_zero q F R S N G d f0 a W v D hq hF hR hG hd h2d hD
    have he0 : Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (entry v zero) ≐
        jetAct q F R S N z (polyTowerEmbed q F R S N G d W a A0) :=
      (poly_towerEmbed_congr q F R S N G d a (.eqRefl W) hP0).eqTrans
        (poly_towerEmbed_act q F R S N G d W a z A0 hq hF hR hG haN)
    exact (poly_mod_idemp q F R S N G d P hq hF hR hG).eqSymm.eqTrans
      (poly_mod_congr q F R S N G d (henc.eqSymm.eqTrans
        (hsp.eqTrans (jet_add_congr q F N he0 (.eqRefl _)))))
  exact poly_ramified_ideal_nilpotent q F R S N f0 a D z k U0 P
    (polyTowerEmbed q F R S N G d W a A0) tail hq hF hR hf0 ha hD hU0 hN1 hz hP_split

/-- Constructive unit inverse in `A` lifted modulo `(z, f0)` by geometric series of order `D · k`. -/
def polyRamifiedUnitInv (q F R S N G d X U D k : PTm n) : PTm n :=
  polyModMul q F R S N G d U
    (polyModGeoSum q F R S N G d (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U)) (D * k))
omit [Coefficients] in
ipra_subst polyRamifiedUnitInv [subst_polyModMul, subst_polyModGeoSum, subst_polySub, subst_jetUnit, PTm.subst_mul]

theorem poly_ramifiedUnitInv_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d X U D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedUnitInv q F R S N G d X U D k) d ≐
      polyRamifiedUnitInv q F R S N G d X U D k :=
  poly_modMul_trunc q F R S N G d _ _ hq hF hR hG

theorem poly_ramified_unit_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 X U A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hinv : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (polySub q F N (jetUnit q F R S N)
          (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) X U)) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z A)
          (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 B))) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    Γ ⊢[PRAAx] polyModMul q F R S N G (a * D) X (polyRamifiedUnitInv q F R S N G (a * D) X U D k) ≐
      jetUnit q F R S N := by
  intro G
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hnil := poly_ramified_ideal_nilpotent q F R S N f0 a D z k U0
    (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U)) A B
    hq hF hR hf0 ha hD hU0 hN hz hinv
  exact poly_mod_unit_lift q F R S N G d X U (D * k) hq hF hR hG hd h2d hnil

theorem poly_ramified_unit_lift_of_coord0 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 W C X u0 A0 : PTm n)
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
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N
      (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W (succ a) ≐ jetZero q F N)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 a ≐ u0)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N f0 a
          (entry (polyTowerDecode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
            f0 a z U0 W C X D k) zero) u0) ≐
      polyMod q F R S N f0 a (jetAct q F R S N z A0)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let U := polyTowerEmbed q F R S N G (a * D) W a u0
    let V := polyRamifiedUnitInv q F R S N G (a * D) X U D k
    Γ ⊢[PRAAx] polyTrunc q F N V (a * D) ≐ V ⋏
      polyModMul q F R S N G (a * D) X V ≐ jetUnit q F R S N := by
  intro G U V
  have pos := le_trans Common.one_le_two hq
  let d := a * D
  have haD := prtr_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prtr_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have h2a_N := prtr_le_succ_two_a_of_hN a D N hD hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let v := polyTowerDecode q F R S N G d f0 a z U0 W C X D k
  let tail := polyRamifiedTailEncode q F R S N G d f0 a W v (pred D)
  let T0 := polyModMul q F R S N G d tail U
  have hX_split : Γ ⊢[PRAAx] polyMod q F R S N G d X ≐
      jetAdd q F N (polyTowerEmbed q F R S N G d W a (entry v zero))
        (polyModMul q F R S N G d f0 tail) :=
    (poly_towerEncode_decode q F R S N f0 a z k U0 W C X D
      hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong).eqSymm.eqTrans
      (poly_towerEncode_split_zero q F R S N G d f0 a W v D hq hF hR hG hd h2d hD)
  have hv_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C X D k hq hF hR hG hf0).andE₁
  have hXU : Γ ⊢[PRAAx] polyModMul q F R S N G d X U ≐
      jetAdd q F N
        (polyTowerEmbed q F R S N G d W a (polyModMul q F R S N f0 a (entry v zero) u0))
        (polyModMul q F R S N G d f0 T0) :=
    (poly_modMul_mod_left q F R S N G d X U hq hF hR hG).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d hX_split (.eqRefl U)).eqTrans
        ((poly_modMul_add_left q F R S N G d _ _ U hq hF hR hG).eqTrans
          (jet_add_congr q F N
            (poly_towerEmbed_mul q F R S N G d f0 W a (entry v zero) u0
              hq hF hR hG hd h2d hf0 hf0W h2a_N
              (poly_towerVecTrunc_at q F N a D v zero hv_tr hD) hu0).eqSymm
            (poly_modMul_assoc q F R S N G d f0 tail U hq hF hR hG h2d))))
  let prod0 := polyModMul q F R S N f0 a (entry v zero) u0
  let eTerm := polyTowerEmbed q F R S N G d W a prod0
  let fT := polyModMul q F R S N G d f0 T0
  have hemb_diff : Γ ⊢[PRAAx]
      polySub q F N (jetUnit q F R S N) eTerm ≐
      jetAct q F R S N z (polyTowerEmbed q F R S N G d W a (polyMod q F R S N f0 a A0)) := by
    refine (poly_sub_congr q F N
      (poly_towerEmbed_unit q F R S N G d W a hq hF hR hG hd ha haN).eqSymm (.eqRefl eTerm)).eqTrans ?_
    refine (poly_towerEmbed_sub q F R S N G d W a
      (jetUnit q F R S N) prod0 hq hF hR hG haN).eqSymm.eqTrans ?_
    refine (poly_towerEmbed_congr q F R S N G d a (.eqRefl W) hinv0).eqTrans ?_
    exact (poly_towerEmbed_congr q F R S N G d a (.eqRefl W)
      (poly_mod_act q F R S N f0 a z A0 hq hF hR hf0)).eqTrans
      (poly_towerEmbed_act q F R S N G d W a z (polyMod q F R S N f0 a A0) hq hF hR hG haN)
  have hneg_fT : Γ ⊢[PRAAx] polyNeg q F N fT ≐
      polyModMul q F R S N G d f0 (polyNeg q F N T0) := by
    let mf := polyMod q F R S N G d f0
    let mT := polyMod q F R S N G d T0
    let nT := polyNeg q F N T0
    have hmul : Γ ⊢[PRAAx] jetScale q F N (pred q) (jetMul q F R S N mf mT) ≐
        jetMul q F R S N mf (polyMod q F R S N G d nT) :=
      ((jet_scale_congr q F N (.eqRefl (pred q)) (jet_mul_comm q F R S N mf mT pos hF)).eqTrans
        ((jet_scale_mul q F R S N (pred q) mT mf pos).eqSymm.eqTrans
          (jet_mul_comm q F R S N (jetScale q F N (pred q) mT) mf pos hF))).eqTrans
        (jet_mul_congr q F R S N (.eqRefl mf)
          (poly_mod_scale q F R S N G d (pred q) T0 hq hF hR hG).eqSymm)
    exact (poly_mod_scale q F R S N G d (pred q) (jetMul q F R S N mf mT) hq hF hR hG).eqSymm.eqTrans
      (poly_mod_congr q F R S N G d hmul)
  have hneg_sum : Γ ⊢[PRAAx] polyNeg q F N (polyModMul q F R S N G d X U) ≐
      jetAdd q F N (polyNeg q F N eTerm) (polyNeg q F N fT) :=
    (poly_neg_congr q F N hXU).eqTrans (poly_neg_add q F N eTerm fT pos)
  have hinv_wit : Γ ⊢[PRAAx] polyMod q F R S N G d
      (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d X U)) ≐
      polyMod q F R S N G d (jetAdd q F N
        (jetAct q F R S N z (polyTowerEmbed q F R S N G d W a (polyMod q F R S N f0 a A0)))
        (polyModMul q F R S N G d f0 (polyNeg q F N T0))) :=
    poly_mod_congr q F R S N G d
      ((jet_add_congr q F N (.eqRefl (jetUnit q F R S N)) hneg_sum).eqTrans
        ((jet_add_assoc q F N (jetUnit q F R S N) (polyNeg q F N eTerm) (polyNeg q F N fT) pos).eqSymm.eqTrans
          (jet_add_congr q F N hemb_diff hneg_fT)))
  refine .andI (poly_ramifiedUnitInv_trunc q F R S N G d X U D k hq hF hR hG) ?_
  exact poly_ramified_unit_lift q F R S N f0 a D z k U0 X U _ (polyNeg q F N T0)
    hq hF hR hf0 ha hD hU0 hN1 hz hinv_wit

theorem poly_ramified_nakayama [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 X M A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X (a * D) ≐ X)
    (hM_red : Γ ⊢[PRAAx] jetScale q F N one M ≐ M)
    (hM : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) M ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z A) (polyModMul q F R S N
          (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 B)))
    (hfix : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) X M ≐ X) :
    Γ ⊢[PRAAx] X ≐ jetZero q F N := by
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hnil := poly_ramified_ideal_nilpotent q F R S N f0 a D z k U0 M A B
    hq hF hR hf0 ha hD hU0 hN hz hM
  exact poly_mod_nakayama_zero q F R S N G d X M (D * k) hq hF hR hG hd h2d hX hM_red hnil hfix

/-- Principalizing witness `(f0^{pred D} · V0 · A) + B` representing `(z·A + f0·B) / f0` when
`U0 · V0 ≡ 1 (mod G, T^N)`. -/
def polyRamifiedPrincipalQuot (q F R S N G d f0 D V0 A B : PTm n) : PTm n :=
  jetAdd q F N
    (polyModMul q F R S N G d (polyModPow q F R S N G d f0 (pred D))
      (polyModMul q F R S N G d V0 A))
    B
omit [Coefficients] in
ipra_subst polyRamifiedPrincipalQuot [subst_jetAdd, subst_polyModMul, subst_polyModPow, PTm.subst_pred]

theorem poly_ramified_ideal_principal_of_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z U0 V0 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hUV : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 V0 ≐
      jetUnit q F R S N) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N (jetAct q F R S N z A)
        (polyModMul q F R S N G d f0 B)) ≐
      polyModMul q F R S N G d (polyMod q F R S N G d f0)
        (polyRamifiedPrincipalQuot q F R S N G d f0 D V0 A B) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let fD_pred := polyModPow q F R S N G d f0 (pred D)
  have hfD_mul : Γ ⊢[PRAAx] polyModMul q F R S N G d f0 fD_pred ≐ jetAct q F R S N z U0 :=
    (poly_modMul_comm q F R S N G d f0 fD_pred hq hF).eqTrans
      ((poly_modPow_succ q F R S N G d f0 (pred D)).eqSymm.eqTrans
        ((poly_modPow_congr q F R S N G d (.eqRefl f0) (prtr_succ_pred D hD)).eqTrans
          (poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN)))
  have htermA : Γ ⊢[PRAAx]
      polyModMul q F R S N G d f0 (polyModMul q F R S N G d fD_pred (polyModMul q F R S N G d V0 A)) ≐
      polyMod q F R S N G d (jetAct q F R S N z A) := by
    refine (poly_modMul_assoc q F R S N G d f0 fD_pred (polyModMul q F R S N G d V0 A)
      hq hF hR hG h2d).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N G d hfD_mul (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_act_left q F R S N G d z U0 (polyModMul q F R S N G d V0 A)
      hq hF hR hG).eqTrans ?_
    refine (jet_act_congr q F R S N (.eqRefl z)
      ((poly_modMul_assoc q F R S N G d U0 V0 A hq hF hR hG h2d).eqSymm.eqTrans
        ((poly_modMul_congr q F R S N G d hUV (.eqRefl A)).eqTrans
          (poly_modMul_unit_left q F R S N G d A hq hF hR hG hd)))).eqTrans ?_
    exact (poly_mod_act q F R S N G d z A hq hF hR hG).eqSymm
  have hRHS : Γ ⊢[PRAAx] polyModMul q F R S N G d (polyMod q F R S N G d f0)
        (polyRamifiedPrincipalQuot q F R S N G d f0 D V0 A B) ≐
      jetAdd q F N (polyMod q F R S N G d (jetAct q F R S N z A)) (polyModMul q F R S N G d f0 B) := by
    unfold polyRamifiedPrincipalQuot
    refine (poly_modMul_mod_left q F R S N G d f0 _ hq hF hR hG).eqTrans ?_
    exact (poly_modMul_add_right q F R S N G d f0 _ B hq hF hR hG).eqTrans
      (jet_add_congr q F N htermA (.eqRefl _))
  refine ((poly_mod_add q F R S N G d (jetAct q F R S N z A) (polyModMul q F R S N G d f0 B)
    hq hF hR hG).eqTrans
    (jet_add_congr q F N (.eqRefl _)
      (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
        (poly_modMul_trunc q F R S N G d f0 B hq hF hR hG)))).eqTrans hRHS.eqSymm

theorem poly_ramified_hensel_lift_of_ideal [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 V0 P m w0 u0 a1 a2 b1 b2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hUV : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 V0 ≐
      jetUnit q F R S N)
    (hmN : Γ ⊢[PRAAx] le m N)
    (hw0 : Γ ⊢[PRAAx] polyTrunc q F N w0 (a * D) ≐ w0)
    (hu0 : Γ ⊢[PRAAx] polyTrunc q F N u0 (a * D) ≐ u0)
    (hf0_P : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) P w0 m ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z a1)
          (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 a2)))
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
          (polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
            (polyDeriv q F N P) w0 (monus m one)) u0) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z b1)
          (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 b2))) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let zf := polyMod q F R S N G d f0
    let a0 := polyRamifiedPrincipalQuot q F R S N G d f0 D V0 a1 a2
    let b0 := polyRamifiedPrincipalQuot q F R S N G d f0 D V0 b1 b2
    let W := polyNewtonRoot q F R S N G d P m w0 u0 (D * k)
    let U := polyNewtonInv q F R S N G d P m w0 u0 (D * k)
    let C := polyNewtonWitC q F R S N G d P m zf w0 u0 a0 b0 (D * k)
    Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W ⋏
      polyTrunc q F N U d ≐ U ⋏
      polyTrunc q F N C d ≐ C ⋏
      polyCompMod q F R S N G d P W m ≐ jetZero q F N ⋏
      polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N P) W (monus m one)) U ≐
        jetUnit q F R S N ⋏
      W ≐ jetAdd q F N w0 (polyModMul q F R S N G d f0 C) := by
  intro G d zf a0 b0 W U C
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hzf_nilp : Γ ⊢[PRAAx] polyModPow q F R S N G d zf (D * k) ≐ jetZero q F N :=
    (poly_modPow_mod_arg q F R S N G d f0 (D * k) hq hF hR hG).eqTrans
      (poly_ramified_param_nilpotent q F R S N f0 a D z k U0 hq hF hR hf0 ha hD hU0 hN hz)
  have ha0 := hf0_P.eqTrans
    (poly_ramified_ideal_principal_of_unit q F R S N f0 a D z U0 V0 a1 a2
      hq hF hR hf0 ha hD hU0 hN hUV)
  have hb0 := hinv0.eqTrans
    (poly_ramified_ideal_principal_of_unit q F R S N f0 a D z U0 V0 b1 b2
      hq hF hR hf0 ha hD hU0 hN hUV)
  have hex := poly_hensel_exact_root q F R S N G d P m zf (D * k) w0 u0 a0 b0
    hq hF hR hG hd h2d hmN hzf_nilp hw0 hu0 ha0 hb0
  refine .andI hex.andE₁ (.andI hex.andE₂.andE₁ (.andI hex.andE₂.andE₂.andE₁
    (.andI hex.andE₂.andE₂.andE₂.andE₁ (.andI hex.andE₂.andE₂.andE₂.andE₂.andE₁ ?_))))
  exact hex.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans
    (jet_add_congr q F N (.eqRefl w0) (poly_modMul_mod_left q F R S N G d f0 C hq hF hR hG))

theorem poly_ramified_hensel_unique_of_ideal [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D z k U0 P m A B U W1 W2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hmN : Γ ⊢[PRAAx] le m N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (a * D) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (a * D) ≐ B)
    (hfA : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) P A m ≐
      jetZero q F N)
    (hfB : Γ ⊢[PRAAx] polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) P B m ≐
      jetZero q F N)
    (hunit : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
      (polyCompMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (polyDeriv q F N P) A (monus m one)) U ≐ jetUnit q F R S N)
    (hdiff : Γ ⊢[PRAAx] polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (polySub q F N B A) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
        (jetAdd q F N (jetAct q F R S N z W1)
          (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 W2))) :
    Γ ⊢[PRAAx] B ≐ A := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtr_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtr_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtr_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let H := polySub q F N B A
  have hH_tr : Γ ⊢[PRAAx] polyTrunc q F N H d ≐ H :=
    poly_trunc_add q F N B (polyNeg q F N A) d pos hB (poly_trunc_scale q F N (pred q) A d pos hA)
  have hH_nilp : Γ ⊢[PRAAx] polyModPow q F R S N G d H (D * k) ≐ jetZero q F N :=
    poly_ramified_ideal_nilpotent q F R S N f0 a D z k U0 H W1 W2 hq hF hR hf0 ha hD hU0 hN hz hdiff
  have hH_mul1 : Γ ⊢[PRAAx] H ≐ polyModMul q F R S N G d H (jetUnit q F R S N) :=
    (poly_mod_eq_self_of_trunc q F R S N G d H hq hF hR hG hH_tr).eqSymm.eqTrans
      (poly_modMul_unit_right q F R S N G d H hq hF hR hG hd).eqSymm
  exact poly_hensel_root_unique_of_unit q F R S N G d P m H (D * k) A B U (jetUnit q F R S N)
    hq hF hR hG hd h2d hmN hH_nilp hA hB hfA hfB hunit hH_mul1

end LeanProofs.IPRA.Algebra.FiniteSeries


