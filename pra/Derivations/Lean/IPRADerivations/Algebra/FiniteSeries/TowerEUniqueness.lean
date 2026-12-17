import IPRADerivations.Algebra.FiniteSeries.TowerEBasis
import IPRADerivations.Algebra.FiniteSeries.TowerRows
import IPRADerivations.Algebra.FiniteSeries.ExactQuotient
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber

/-! # Mod-`p` Annihilation and `ℤ/p^k`-Uniqueness of `E`-Basis Coordinates

This module proves uniqueness of `E`-basis coordinates in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)`
(`q = p^k`, `F = D · a`, `X = f₀(Y)`) over `E = (ℤ/q)[w]/(f₀)`:
- residue compatibility of componentwise `E`-images (`tower_e_image_residue`),
- mod-`p` annihilation (`tower_e_zero_mod_p_of_res`, `tower_e_zero_mod_p`) via projection to
  `(ℤ/p)[y]/(f₀(y)^D)` and degree uniqueness,
- inductive Hensel lifting modulo `p^m` (`1 ≤ m ≤ k`) using `exact_quotient` to uniqueness of the
  `E`-basis expansion over `ℤ/p^k` (`tower_e_unique_zero`, `tower_e_unique`, `tower_e_digits_eval`).

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded
  packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_of_eq' eq_of_dvd' dvd_trans')
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (dvd_trans_all)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (dvd_cancel)
open MonicCoefficients (monic_unit_action monic_eval_self monic_eval_hom generator_power)

section TowerEBasisUniqueness

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def prefixSeqBody : PTm 2 :=
  let a := fstT (var 1)
  let c := sndT (var 1)
  sg (monus a (var 0)) * entry c (var 0)

private def prefixSeq (N a c : PTm n) : PTm n :=
  sequence prefixSeqBody N (pairT a c)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst prefixSeq [subst_sequence]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem prefix_seq_low (N a c i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (prefixSeq N a c) i ≐ entry c i := by
  refine (sequence_decode prefixSeqBody hi).eqTrans ?_
  ipra_eval [prefixSeqBody, subst_entry]
  ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ ha), one_mul]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem prefix_seq_high (N a c i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] le a i) :
    Γ ⊢[PRAAx] entry (prefixSeq N a c) i ≐ zero := by
  refine (sequence_decode prefixSeqBody hi).eqTrans ?_
  ipra_eval [prefixSeqBody, subst_entry]
  exact (congrMul ((Common.congrSg ha).eqTrans sg_zero) (.eqRefl _)).eqTrans (zero_mul _)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem packed_eval_prefix_seq (p F r T y N a c : PTm n)
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] packedEval p F r T y a (prefixSeq N a c) ≐ packedEval p F r T y a c := by
  unfold packedEval
  refine fold_congr _ _ p F a _ _ ?_
  ipra_enter [hi] with [haN] using [subst_crossData, subst_prefixSeq]
  ipra_scope i sh Δ shifting [p, F, r, T, y, N, a, c]
  exact (monic_eval_term p' F' r' T' y' _ i).eqTrans
    ((scale_scalar_congr p' F' _ (prefix_seq_low N' a' c' i (lt_of_lt_of_le hi haN) hi)).eqTrans
      (monic_eval_term p' F' r' T' y' c' i).eqSymm)

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem scalar_image_prefix_trunc (p F N a c : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] polyTrunc p F N (scalarImage p F N (prefixSeq N a c)) a ≐
      scalarImage p F N (prefixSeq N a c) := by
  refine poly_trunc_of_red_deg p F N _ a hp (scalar_image_reduced p F N _ hp) ?_
  unfold polyDegLt
  ipra_enter [hi, ha] with [hp] using [subst_scalarImage, subst_prefixSeq]
  ipra_scope i sh Δ shifting [p, F, N, a, c]
  refine (scalar_image_at p' F' N' _ i hi).eqTrans ?_
  refine (scale_scalar_congr p' F' _ (prefix_seq_high N' a' c' i hi ha)).eqTrans ?_
  exact coeff_scale_zero p' F' (basis p' F' zero) hp

omit [MonicCoefficients] [PackedMonicCoefficients] in
/-- Residue compatibility of componentwise `E`-images along a coefficient homomorphism `φ`. -/
theorem tower_e_image_residue (p q F R S G r T x W a D M wbar : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x)
    (hw : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W x ≐ wbar) :
    Γ ⊢[PRAAx]
      jetMap (composeBody projectBody packedEvalBody) D x (towerEImages q F R S W a D M) ≐
      towerEImages p G r T wbar a D M := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hq, hp, hom, hw]
    using [subst_jetMap, subst_towerEImages, subst_packedEvalData]
  ipra_scope j sh Δ shifting [p, q, F, R, S, G, r, T, x, W, a, D, M, wbar]
  refine (jet_map_at (composeBody projectBody packedEvalBody) D' x' _ j hj).eqTrans ?_
  refine (congrInst2 _ (tower_e_images_at q' F' R' S' W' a' D' M' j hj) (.eqRefl x')).eqTrans ?_
  refine (coeff_map_packed_eval _ q' F' R' S' p' G' r' T' x' W' a' (entry M' j) hq hp hom).eqTrans ?_
  exact (packed_eval_point_congr p' G' r' T' a' (entry M' j) hw).eqTrans
    (tower_e_images_at p' G' r' T' wbar' a' D' M' j hj).eqSymm

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem jet_bound_of_trunc (q F N A b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] polyTrunc q F N A b ≐ A) :
    Γ ⊢[PRAAx] jetBound q F N A b := by
  unfold jetBound
  ipra_enter [hi, hb] with [hq, h] using [subst_polyTrunc]
  exact poly_entry_zero_of_trunc _ _ _ _ _ _ hq h hi hb

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem rows_zero_of_jet_scale_zero (q a t B : PTm n)
    (h : Γ ⊢[PRAAx] jetScale q a t one B ≐ jetZero q a t) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift a)) := by
  ipra_enter [hj] with [h] using [subst_coeffScale, subst_entry, subst_coeffZero, subst_jetScale, subst_jetZero]
  ipra_scope j sh Δ shifting [q, a, t, B]
  exact (jet_scale_at q' a' t' one B' j hj).eqSymm.eqTrans
    ((entry_congr h (.eqRefl j)).eqTrans (jet_zero_at q' a' t' j hj))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem jet_scale_zero_of_rows (q a t B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift a))) :
    Γ ⊢[PRAAx] jetScale q a t one B ≐ jetZero q a t := by
  refine packed_vectors_eq_of_entries t _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] using [subst_jetScale, subst_jetZero, subst_entry]
  ipra_scope j sh Δ shifting [q, a, t, B]
  exact (jet_scale_at q' a' t' one B' j hj).eqTrans
    ((h.allOpen.wk.impE hj).eqTrans (jet_zero_at q' a' t' j hj).eqSymm)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem jet_scale_zero_succ (q a t B : PTm n)
    (hprev : Γ ⊢[PRAAx] jetScale q a t one B ≐ jetZero q a t)
    (hbt : Γ ⊢[PRAAx] coeffScale q a one (entry B t) ≐ coeffZero q a) :
    Γ ⊢[PRAAx] jetScale q a (succ t) one B ≐ jetZero q a (succ t) := by
  refine packed_vectors_eq_of_entries (succ t) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hprev, hbt] using [subst_jetScale, subst_jetZero, subst_entry, subst_coeffScale]
  ipra_scope j sh Δ shifting [q, a, t, B]
  refine (jet_scale_at q' a' (succ t') one B' j hj).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_zero_at q' a' (succ t') j hj).eqSymm
  ipra_cases (Order.lt_succ_cases hj) as [hprev_lt, heq] with [hprev, hbt]
  · exact (jet_scale_at q' a' t' one B' j hprev_lt).eqSymm.eqTrans
      ((entry_congr hprev (.eqRefl j)).eqTrans (jet_zero_at q' a' t' j hprev_lt))
  · exact (scalar_right_congr q' a' one (entry_congr (.eqRefl B') heq)).eqTrans hbt

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem jet_scale_one_zero_mod_one (a D B : PTm n) :
    Γ ⊢[PRAAx] jetScale one a D one B ≐ jetZero one a D := by
  refine jet_scale_zero_of_rows one a D B ?_
  ipra_enter [hj] using [subst_coeffScale, subst_entry, subst_coeffZero]
  ipra_scope j sh Δ shifting [a, D, B]
  refine scale_one_zero_of_dvd one a' (entry B' j) (le_refl one) ?_
  ipra_enter [hi] using [subst_entry]
  exact dvd_of_eq (d' := zero) (one_mul _).eqSymm

omit [PackedMonicCoefficients] in
private theorem peel_e_slot_mod_p (p F rD T y zbar wbar cbar N A D a B t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hD : Γ ⊢[PRAAx] le one D) (_ha : Γ ⊢[PRAAx] le one a) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (hAp : Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a)
    (hzbar : Γ ⊢[PRAAx] zbar ≐ packedEval p F rD T y (succ a) A)
    (hy : Γ ⊢[PRAAx] y ≐ basis p F one)
    (leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one)
    (hAp_high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hw_eq : Γ ⊢[PRAAx] wbar ≐ coeffAdd p F y (coeffMul p F rD T zbar cbar))
    (nil : Γ ⊢[PRAAx] coeffPower p F rD T zbar D ≐ coeffZero p F)
    (hsum_0 : Γ ⊢[PRAAx] towerEval p F rD T zbar D (towerEImages p F rD T wbar a D B) ≐ coeffZero p F)
    (ht : Γ ⊢[PRAAx] lt t D)
    (prev : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      coeffScale (Syn.shift p) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift p) (Syn.shift a))) :
    Γ ⊢[PRAAx] coeffScale p a one (entry B t) ≐ coeffZero p a := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  let s := monus (pred D) t
  have hD_pred : Γ ⊢[PRAAx] succ (pred D) ≐ D := (Common.pos_of_one_le hD).eqSymm
  have hst_pred : Γ ⊢[PRAAx] s + t ≐ pred D :=
    (add_comm s t).eqTrans (eq_add_of_le (Order.le_of_lt_succ (le_congr (.eqRefl (succ t)) hD_pred.eqSymm ht))).eqSymm
  have hstD : Γ ⊢[PRAAx] succ (s + t) ≐ D := (congrSucc hst_pred).eqTrans hD_pred
  have hsplitD : Γ ⊢[PRAAx] succ t + monus D (succ t) ≐ D := (eq_add_of_le ht).eqSymm
  let rows := towerEImages p F rD T wbar a D B
  have hrows_split : Γ ⊢[PRAAx] towerEval p F rD T zbar D rows ≐
      coeffAdd p F (towerEval p F rD T zbar (succ t) rows)
        (coeffMul p F rD T (coeffPower p F rD T zbar (succ t))
          (towerTail p F rD T zbar (succ t) (monus D (succ t)) rows)) :=
    (tower_eval_congr p F rD T (.eqRefl zbar) hsplitD.eqSymm (.eqRefl rows)).eqTrans
      (tower_eval_split p F rD T zbar (succ t) (monus D (succ t)) rows hp hF1 hrD)
  have hzp_tail0 : Γ ⊢[PRAAx]
      coeffMul p F rD T (coeffPower p F rD T zbar s)
        (coeffMul p F rD T (coeffPower p F rD T zbar (succ t))
          (towerTail p F rD T zbar (succ t) (monus D (succ t)) rows)) ≐
      coeffZero p F := by
    refine (coeff_mul_assoc p F rD T (coeffPower p F rD T zbar s)
      (coeffPower p F rD T zbar (succ t)) _ hp hF1 hrD).eqSymm.eqTrans ?_
    have hpowD : Γ ⊢[PRAAx]
        coeffMul p F rD T (coeffPower p F rD T zbar s) (coeffPower p F rD T zbar (succ t)) ≐
        coeffZero p F :=
      (coeff_power_add p F rD T zbar s (succ t) hp hF1 hrD).eqSymm.eqTrans
        ((coeff_power_congr p F rD T (.eqRefl zbar) ((add_succ s t).eqTrans hstD)).eqTrans nil)
    exact (mul_pair_congr p F rD T hpowD (.eqRefl _)).eqTrans (empty_left_product p F rD T _)
  have hpref0 : Γ ⊢[PRAAx] towerEval p F rD T zbar t rows ≐ coeffZero p F := by
    dsimp only [rows]
    refine tower_eval_vanish p F rD T zbar t _ posp hF1 ?_
    ipra_enter [hj] with [posp, hF1, ht] using [subst_towerEImages, subst_entry, subst_coeffScale, subst_coeffZero]
    ipra_scope j sh Δ shifting [p, F, rD, T, wbar, a, D, B, t]
    have hjD : Δ ⊢[PRAAx] lt j D' := lt_of_lt_of_le hj (le_of_lt ht)
    have hbj : Δ ⊢[PRAAx] coeffScale p' a' one (entry B' j) ≐ coeffZero p' a' :=
      prev.allOpen.wk.impE hj
    have hred1 : Δ ⊢[PRAAx] packedEval p' F' rD' T' wbar' a' (entry B' j) ≐
        packedEval p' F' rD' T' wbar' a' (coeffZero p' a') :=
      (monic_eval_reduced p' F' rD' T' wbar' a' (entry B' j) posp).eqSymm.eqTrans
        ((monic_eval_scale p' F' rD' T' wbar' a' one (entry B' j) posp).eqSymm.eqTrans
          (monic_eval_congr p' F' rD' T' wbar' a' hbj))
    have hzero : Δ ⊢[PRAAx] packedEval p' F' rD' T' wbar' a' (coeffZero p' a') ≐ coeffZero p' F' :=
      (monic_eval_at p' F' rD' T' wbar' a' (coeffZero p' a')).eqSymm.eqTrans
        (monic_eval_additive p' F' rD' T' wbar' a' posp).andE₁
    exact (scalar_right_congr p' F' one ((tower_e_images_at p' F' rD' T' wbar' a' D' B' j hjD).eqTrans
      (hred1.eqTrans hzero))).eqTrans (Coefficients.scalar_zero_vec p' F' one)
  have hsuc_eq : Γ ⊢[PRAAx] towerEval p F rD T zbar (succ t) rows ≐
      coeffMul p F rD T (coeffPower p F rD T zbar t) (packedEval p F rD T wbar a (entry B t)) :=
    (tower_e_prefix_succ p F rD T wbar zbar a D t B ht).eqTrans
      ((sum_congr p F hpref0 (.eqRefl _)).eqTrans (zero_add_product p F rD T _ _ posp))
  have hterm_w : Γ ⊢[PRAAx]
      coeffMul p F rD T (coeffPower p F rD T zbar (pred D))
        (packedEval p F rD T wbar a (entry B t)) ≐ coeffZero p F := by
    have h0 := (mul_pair_congr p F rD T (.eqRefl (coeffPower p F rD T zbar s)) hsum_0).eqTrans
      (empty_product p F rD T _)
    have h1 : Γ ⊢[PRAAx] coeffMul p F rD T (coeffPower p F rD T zbar s) (towerEval p F rD T zbar D rows) ≐
        coeffMul p F rD T (coeffPower p F rD T zbar (pred D)) (packedEval p F rD T wbar a (entry B t)) := by
      refine (mul_pair_congr p F rD T (.eqRefl _) hrows_split).eqTrans ?_
      refine (mul_add_vec p F rD T _ _ _ posp).eqTrans ?_
      refine (sum_congr p F
        (mul_pair_congr p F rD T (.eqRefl _) hsuc_eq) hzp_tail0).eqTrans ?_
      refine (add_comm_vec p F _ _).eqTrans ((zero_add_product p F rD T _ _ posp).eqTrans ?_)
      refine (coeff_mul_assoc p F rD T (coeffPower p F rD T zbar s) (coeffPower p F rD T zbar t) _ hp hF1 hrD).eqSymm.eqTrans ?_
      exact mul_pair_congr p F rD T
        ((coeff_power_add p F rD T zbar s t hp hF1 hrD).eqSymm.eqTrans
          (coeff_power_congr p F rD T (.eqRefl zbar) hst_pred)) (.eqRefl _)
    exact h1.eqSymm.eqTrans h0
  have hshift := packed_eval_shift_diff p F rD T y zbar cbar wbar a (entry B t) hp hF1 hrD hw_eq
  have hkill_diff : Γ ⊢[PRAAx]
      coeffMul p F rD T (coeffPower p F rD T zbar (pred D))
        (coeffMul p F rD T zbar (packedEvalShiftDiff p F rD T y zbar cbar a (entry B t))) ≐
      coeffZero p F := by
    refine (coeff_mul_assoc p F rD T (coeffPower p F rD T zbar (pred D)) zbar _ hp hF1 hrD).eqSymm.eqTrans ?_
    refine (mul_pair_congr p F rD T
      ((coeff_power_succ p F rD T zbar (pred D)).eqSymm.eqTrans
        (coeff_power_congr p F rD T (.eqRefl zbar) hD_pred)) (.eqRefl _)).eqTrans ?_
    exact (mul_pair_congr p F rD T nil (.eqRefl _)).eqTrans (empty_left_product p F rD T _)
  have hterm_y : Γ ⊢[PRAAx]
      coeffMul p F rD T (packedEval p F rD T y a (entry B t)) (coeffPower p F rD T zbar (pred D)) ≐
      coeffZero p F := by
    refine (coeff_mul_comm p F rD T _ _ posp hF1).eqTrans ?_
    have hsplit_w : Γ ⊢[PRAAx]
        coeffMul p F rD T (coeffPower p F rD T zbar (pred D)) (packedEval p F rD T wbar a (entry B t)) ≐
        coeffMul p F rD T (coeffPower p F rD T zbar (pred D)) (packedEval p F rD T y a (entry B t)) := by
      refine (mul_pair_congr p F rD T (.eqRefl _) hshift).eqTrans ?_
      refine (mul_add_vec p F rD T _ _ _ posp).eqTrans ?_
      refine (sum_congr p F (.eqRefl _) hkill_diff).eqTrans ?_
      exact (add_comm_vec p F _ _).eqTrans (zero_add_product p F rD T _ _ posp)
    exact hsplit_w.eqSymm.eqTrans hterm_w
  let P := scalarImage p F N (prefixSeq N a (entry B t))
  let G := jetPower p F rD T N (scalarImage p F N A) (pred D)
  let Q := jetMul p F rD T N P G
  let C_q := scalarConv N (prefixSeq N a (entry B t)) (scalarPow N A (pred D))
  have hP_tr : Γ ⊢[PRAAx] polyTrunc p F N P a ≐ P := scalar_image_prefix_trunc p F N a (entry B t) posp
  have hA_mon : Γ ⊢[PRAAx] polyMonic p F rD T N (scalarImage p F N A) a :=
    scalar_image_monic p p F rD T N A a hp posp selfp hF1 hrD haN leadp hAp_high
  have hD_sum : Γ ⊢[PRAAx] a + a * pred D ≐ F :=
    (by ipra_ring : Γ ⊢[PRAAx] a + a * pred D ≐ succ (pred D) * a).eqTrans
      ((congrMul hD_pred (.eqRefl a)).eqTrans hFD)
  have hap_lt_F : Γ ⊢[PRAAx] le (a * pred D) F :=
    le_congr (.eqRefl _) hD_sum (le_add_left (a * pred D) a)
  have hFN : Γ ⊢[PRAAx] lt F N := lt_of_le_of_lt (le_succ_self F) size
  have hap_lt_N : Γ ⊢[PRAAx] lt (a * pred D) N := lt_of_le_of_lt hap_lt_F hFN
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le F) hFN
  have hG_mon : Γ ⊢[PRAAx] polyMonic p F rD T N G (a * pred D) :=
    poly_monic_power p F rD T N (scalarImage p F N A) a (pred D) hp hF1 hrD hN0 hA_mon hap_lt_N
  have hG_tr : Γ ⊢[PRAAx] polyTrunc p F N G (succ (a * pred D)) ≐ G := hG_mon.andE₂.andE₁
  have haN_le : Γ ⊢[PRAAx] le a N := le_of_lt haN
  have hG_im : Γ ⊢[PRAAx] G ≐ scalarImage p F N (scalarPow N A (pred D)) :=
    jet_power_image p F rD T N A (pred D) hp hF1 hrD
  have hQ_im : Γ ⊢[PRAAx] Q ≐ scalarImage p F N C_q :=
    (jet_mul_congr p F rD T N (.eqRefl P) hG_im).eqTrans
      (jet_mul_image p F rD T N (prefixSeq N a (entry B t)) (scalarPow N A (pred D)) hp hF1 hrD)
  have hQ_tr : Γ ⊢[PRAAx] polyTrunc p F N Q F ≐ Q :=
    (poly_trunc_congr p F N (.eqRefl Q) hD_sum.eqSymm).eqTrans
      (poly_trunc_mul_succ_right p F rD T N P G a (a * pred D) posp hP_tr hG_tr)
  have hsum_le_N : Γ ⊢[PRAAx] le (a + succ (a * pred D)) N :=
    le_congr ((add_succ a (a * pred D)).eqTrans (congrSucc hD_sum)).eqSymm (.eqRefl N) (le_of_lt size)
  have hsap_le_N : Γ ⊢[PRAAx] le (succ (a * pred D)) N :=
    le_trans (le_add_left (succ (a * pred D)) a) hsum_le_N
  have hQ_eval_0 : Γ ⊢[PRAAx] towerEval p F rD T y N Q ≐ coeffZero p F := by
    have hP_eval : Γ ⊢[PRAAx] towerEval p F rD T y a P ≐ packedEval p F rD T y a (entry B t) :=
      (tower_eval_packed p F rD T y a N (prefixSeq N a (entry B t)) hp hF1 hrD haN_le).eqTrans
        (packed_eval_prefix_seq p F rD T y N a (entry B t) haN_le)
    have hG_eval : Γ ⊢[PRAAx] towerEval p F rD T y (succ (a * pred D)) G ≐
        coeffPower p F rD T zbar (pred D) := by
      have jbG := jet_bound_of_trunc p F N G (succ (a * pred D)) posp hG_tr
      have hz_y : Γ ⊢[PRAAx] towerEval p F rD T y N (scalarImage p F N A) ≐ zbar :=
        (tower_eval_congr p F rD T hy (.eqRefl N) (.eqRefl _)).eqTrans
          ((tower_eval_scalar p F rD T (basis p F one) N A a hp hF1 hrD hAp haN).eqTrans
            ((packed_eval_point_congr p F rD T (succ a) A hy.eqSymm).eqTrans hzbar.eqSymm))
      refine (tower_eval_bound p F rD T y N G (succ (a * pred D)) hp hF1 hrD jbG hsap_le_N).eqSymm.eqTrans ?_
      refine (poly_eval_monic_power p F rD T y N (scalarImage p F N A) a (pred D)
        hp hF1 hrD hN0 hA_mon hap_lt_N).eqTrans ?_
      exact coeff_power_congr p F rD T hz_y (.eqRefl (pred D))
    have hQ_mul := tower_eval_jet_mul p F rD T y N P G a (succ (a * pred D)) hp hF1 hrD hsum_le_N
      (jet_bound_of_trunc p F N P a posp hP_tr)
      (jet_bound_of_trunc p F N G (succ (a * pred D)) posp hG_tr)
    exact hQ_mul.eqTrans ((mul_pair_congr p F rD T hP_eval hG_eval).eqTrans hterm_y)
  have hQ_eval_sc : Γ ⊢[PRAAx] towerEval p F rD T y N Q ≐ coeffScale p F one C_q := by
    have jbQ := jet_bound_of_trunc p F N Q F posp hQ_tr
    refine (tower_eval_bound p F rD T y N Q F hp hF1 hrD jbQ (le_of_lt hFN)).eqTrans ?_
    refine (tower_eval_congr p F rD T (.eqRefl y) (.eqRefl F) hQ_im).eqTrans ?_
    refine (tower_eval_packed p F rD T y F N C_q hp hF1 hrD (le_of_lt hFN)).eqTrans ?_
    exact (packed_eval_point_congr p F rD T F C_q hy).eqTrans (monic_eval_self p F rD T C_q hp hF hrD)
  have hCq_0 : Γ ⊢[PRAAx] coeffScale p F one C_q ≐ coeffZero p F := hQ_eval_sc.eqSymm.eqTrans hQ_eval_0
  have hQ_0 : Γ ⊢[PRAAx] Q ≐ jetZero p F N := by
    refine poly_eq_of_entries p F N Q (jetZero p F N)
      (poly_red_of_trunc p F N Q F posp hQ_tr) (poly_zero_red p F N) ?_
    ipra_enter [hi] with [hp, hF1, posp, hCq_0, hQ_im, hQ_tr] using [subst_jetZero]
    ipra_scope i sh Δ shifting [p, F, N, C_q, Q]
    ipra_cases (lt_or_le i F') as [hlo, hhi] with [hp, hF1, posp, hCq_0, hQ_im, hQ_tr, hi]
    · have hdvd := dvd_of_scale_one_zero p' F' C_q' i posp hCq_0 hlo
      have hQi := (entry_congr hQ_im (.eqRefl i)).eqTrans (scalar_image_at p' F' N' C_q' i hi)
      exact hQi.eqTrans ((ModularCoefficients.coeff_scale_dvd p' F' (entry C_q' i)
        (basis p' F' zero) posp hdvd).eqTrans (jet_zero_at p' F' N' i hi).eqSymm)
    · exact (poly_entry_zero_of_trunc p' F' N' Q' F' i posp hQ_tr hi hhi).eqTrans
        (jet_zero_at p' F' N' i hi).eqSymm
  have hP_0 : Γ ⊢[PRAAx] P ≐ jetZero p F N :=
    (poly_div_unique_zero p F rD T N P G (jetZero p F N) a (a * pred D)
      hp hF1 hrD hG_mon hP_tr (poly_trunc_zero p F N (a * pred D) posp)
      (le_congr hD_sum.eqSymm (.eqRefl N) (le_of_lt hFN))
      ((jet_add_congr p F N hQ_0 (.eqRefl _)).eqTrans
        (poly_zero_add p F N (jetZero p F N) posp (poly_zero_red p F N)))).andE₁
  dsimp only [P] at hP_0
  refine scale_one_zero_of_dvd p a (entry B t) posp ?_
  ipra_enter [hi] with [hp, hF1, posp, haN_le, hP_0] using [subst_entry, subst_scalarImage, subst_prefixSeq, subst_jetZero]
  ipra_scope i sh Δ shifting [p, F, N, a, B, t]
  have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_lt_of_le hi haN_le
  have hp_at := (scalar_image_at p' F' N' (prefixSeq N' a' (entry B' t')) i hiN).eqSymm.eqTrans
    ((entry_congr hP_0 (.eqRefl i)).eqTrans (jet_zero_at p' F' N' i hiN))
  have hb_at : Δ ⊢[PRAAx] coeffScale p' F' (entry (entry B' t') i) (basis p' F' zero) ≐ coeffZero p' F' :=
    (scale_scalar_congr p' F' _ (prefix_seq_low N' a' (entry B' t') i hiN hi).eqSymm).eqTrans hp_at
  exact dvd_of_scale_basis_zero p' F' _ hp hF1 hb_at

/-- Mod-`p` annihilation from residue vanishing: if the `ρ_D` projection of
`towerEEval q F R S W X a D B` vanishes in `(ℤ/p)[y]/(f₀(y)^D)`, then every coordinate of
every `E`-digit `B j` is divisible by `p`. -/
theorem tower_e_zero_mod_p_of_res (p k F N A D a R S T U0 X W C B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (hres :
      let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
      let xD := pairT (pairT p F) (packedEvalData p F rD T (basis p F one) F)
      Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
          (towerEEval (pw p k) F R S W X a D B) xD ≐ coeffZero p F) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift p) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift p) (Syn.shift a)) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  let q := pw p k
  let Y := basis q F one
  let R₀ := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
  let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
  let φ := composeBody projectBody packedEvalBody
  let y := basis p F one
  let xD := pairT (pairT p F) (packedEvalData p F rD T y F)
  let zbar := packedEval p F rD T y (succ a) A
  let wbar := inst2 φ W xD
  let cbar := inst2 φ C xD
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hrD : Γ ⊢[PRAAx] lt rD (pw p F) := generator_relation_lt p F _ posp
  have hD_add : Γ ⊢[PRAAx] D + zero ≐ D := add_zero D
  have data := tower_residue_parameter p q F F N A D D zero a S T U0
    hp hq hd hF hFD size hF hFD hD_add haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom φ q F R S p F rD T xD := by
    have h1 : Γ ⊢[PRAAx] coeffHom φ q F R₀ S p F rD T xD := data.andE₁
    ipra_rw [hR]
    exact h1
  have gen : Γ ⊢[PRAAx] inst2 φ Y xD ≐ y := data.andE₂.andE₁
  have nil : Γ ⊢[PRAAx] coeffPower p F rD T zbar D ≐ coeffZero p F := data.andE₂.andE₂
  have hz_img : Γ ⊢[PRAAx] inst2 φ X xD ≐ zbar :=
    (congrInst2 φ hX (.eqRefl xD)).eqTrans
      ((coeff_map_packed_eval φ q F R S p F rD T xD Y (succ a) A posq posp hom).eqTrans
        (packed_eval_point_congr p F rD T (succ a) A gen))
  have hw_eq : Γ ⊢[PRAAx] wbar ≐ coeffAdd p F y (coeffMul p F rD T zbar cbar) :=
    (congrInst2 φ hW (.eqRefl xD)).eqTrans
      ((coeff_map_add φ q F R S p F rD T xD Y (coeffMul q F R S X C) hom).eqTrans
        (sum_congr p F gen ((coeff_map_mul φ q F R S p F rD T xD X C hom).eqTrans
          (mul_pair_congr p F rD T hz_img (.eqRefl cbar)))))
  have hsum_0 : Γ ⊢[PRAAx]
      towerEval p F rD T zbar D (towerEImages p F rD T wbar a D B) ≐ coeffZero p F := by
    have hmap := coeff_map_tower_eval φ q F R S p F rD T xD X D
      (towerEImages q F R S W a D B) hom
    have him := tower_e_image_residue p q F R S F rD T xD W a D B wbar posq posp hom (.eqRefl wbar)
    exact ((tower_eval_congr p F rD T hz_img (.eqRefl D) him).eqSymm.eqTrans hmap.eqSymm).eqTrans hres
  have hAp := scalar_image_vanish p q F N A a posp posq hd high
  have leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (remdvd (Common.pos_of_one_le posp) (Common.pos_of_one_le posq) hd).eqSymm.eqTrans
      ((congrAp2 remF lead (.eqRefl p)).eqTrans
        (Division.div_mod_of_lt (Common.pos_of_one_le posp) hp).andE₂)
  have hAp_high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    ipra_enter [hi, ha_i] with [hd] using [subst_entry]
    exact dvd_trans_all hd ((high.allOpen.wk2.impE hi).impE ha_i)
  have himp (t : PTm n) : Γ ⊢[PRAAx] le t D ⟶ jetScale p a t one B ≐ jetZero p a t := by
    ipra_induct t using [subst_jetScale, subst_jetZero]
    · ipra_enter [_ht]
      refine packed_vectors_eq_of_entries zero _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
      ipra_enter [h0]
      exact lt_zero_absurd _ h0
    · ipra_step [ih] with [hp, hF, hrD, hD, ha, hFD, size, haN, hAp, leadp, hAp_high,
        hw_eq, nil, hsum_0]
        using [subst_jetScale, subst_jetZero]
      ipra_enter [ht'] with [ih, hp, hF, hrD, hD, ha, hFD, size, haN, hAp, leadp, hAp_high,
        hw_eq, nil, hsum_0]
        using [subst_jetScale, subst_jetZero]
      ipra_scope t' sh Δ shifting [p, F, rD, T, y, zbar, wbar, cbar, N, A, D, a, B]
      have hprev_jet : Δ ⊢[PRAAx] jetScale p' a' t' one B' ≐ jetZero p' a' t' :=
        ih.impE (le_trans (le_succ_self t') ht')
      have prev := rows_zero_of_jet_scale_zero p' a' t' B' hprev_jet
      have hbt := peel_e_slot_mod_p p' F' rD' T' y' zbar' wbar' cbar' N' A' D' a' B' t'
        hp hF hrD hD ha hFD size haN hAp
        (by simpa [sh, zbar', zbar, p', F', rD', T', y', y, a', A', Syn.shift,
          subst_packedEval, subst_basis, PTm.subst_succ, PTm.subst_zero] using Prf.eqRefl (Γ := Δ) zbar')
        (by simpa [sh, y', y, p', F', Syn.shift, subst_basis, PTm.subst_succ, PTm.subst_zero]
          using Prf.eqRefl (Γ := Δ) y')
        leadp
        (by simpa [sh, N', a', p', A', Syn.shift, Syn.subst_subst, Syn.subst_var,
          Syn.up, subst_entry, subst_lt] using hAp_high)
        hw_eq nil hsum_0 ht' prev
      exact jet_scale_zero_succ p' a' t' B' hprev_jet hbt
  exact rows_zero_of_jet_scale_zero p a D B ((himp D).impE (le_refl D))

/-- Mod-`p` annihilation: if `towerEEval q F R S W X a D B ≐ coeffZero q F` then every `E`-digit
`B j` (`j < D`) is divisible by `p` on coordinates `< a`. -/
theorem tower_e_zero_mod_p (p k F N A D a R S T U0 X W C B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (hz : Γ ⊢[PRAAx] towerEEval (pw p k) F R S W X a D B ≐ coeffZero (pw p k) F) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift p) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift p) (Syn.shift a)) := by
  let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
  let xD := pairT (pairT p F) (packedEvalData p F rD T (basis p F one) F)
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le posp k
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hF1 := le_trans Common.one_le_two hF
  have hz_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one (towerEEval (pw p k) F R S W X a D B) ≐
      coeffZero (pw p k) F :=
    (tower_e_eval_reduced (pw p k) F R S W X a D B posq).eqTrans hz
  have hz_p : Γ ⊢[PRAAx] coeffScale p F one (towerEEval (pw p k) F R S W X a D B) ≐ coeffZero p F := by
    refine scale_one_zero_of_dvd p F _ posp ?_
    ipra_enter [hi] with [posq, hd, hz_red] using [subst_entry, subst_towerEEval, pw]
    exact dvd_trans_all hd (dvd_of_scale_one_zero _ _ _ _ posq hz_red hi)
  have hres := resid_zero_of_mod_p p F F rD T (basis p F one) (towerEEval (pw p k) F R S W X a D B)
    hp hF1 hz_p
  exact tower_e_zero_mod_p_of_res p k F N A D a R S T U0 X W C B
    hp hk hF hD ha hFD size haN lead high hR hX hW hres

private def exactDivTableBody : PTm 2 :=
  let qa := fstT (fstT (var 1))
  let mB := sndT (var 1)
  quotientVector (fstT mB) (sndT qa) (coeffScale (fstT qa) (sndT qa) one (entry (sndT mB) (var 0)))

private def exactDivTable (q a m D B : PTm n) : PTm n :=
  sequence exactDivTableBody D (pairT (pairT (pairT q a) D) (pairT m B))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst exactDivTable [subst_sequence]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem exact_div_table_at (q a m D B j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (exactDivTable q a m D B) j ≐
      quotientVector m a (coeffScale q a one (entry B j)) := by
  refine (sequence_decode exactDivTableBody hj).eqTrans ?_
  ipra_eval [exactDivTableBody, subst_quotientVector, subst_coeffScale, subst_entry]

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem exact_div_row_div (q a p m B j : PTm n)
    (_posp : Γ ⊢[PRAAx] le one p) (posq : Γ ⊢[PRAAx] le one q)
    (hpm_pos : Γ ⊢[PRAAx] le one (pw p m)) (hpm_dvd_q : Γ ⊢[PRAAx] dvd (pw p m) q)
    (hprev_j : Γ ⊢[PRAAx] coeffScale (pw p m) a one (entry B j) ≐ coeffZero (pw p m) a) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      dvd (Syn.shift (pw p m))
        (entry (Syn.shift (coeffScale q a one (entry B j))) (var 0))) := by
  ipra_enter [hi] with [posq, hpm_pos, hpm_dvd_q, hprev_j] using [subst_coeffScale, subst_entry, pw]
  ipra_scope i sh Δ shifting [q, a, p, m, B, j]
  have hB_prev : Δ ⊢[PRAAx] dvd (pw p' m') (entry (entry B' j') i) :=
    dvd_of_scale_one_zero (pw p' m') a' (entry B' j') i hpm_pos hprev_j hi
  have hes : Δ ⊢[PRAAx] entry (coeffScale q' a' one (entry B' j')) i ≐
      rem (one * entry (entry B' j') i) q' := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q' a' one (entry B' j') i hi
  exact (congrAp2 remF hes (.eqRefl _)).eqTrans
    ((remdvd (Common.pos_of_one_le hpm_pos) (Common.pos_of_one_le posq) hpm_dvd_q).eqTrans
      ((congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans hB_prev))

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem exact_div_table_div (q a p m D B : PTm n)
    (posp : Γ ⊢[PRAAx] le one p) (posq : Γ ⊢[PRAAx] le one q)
    (hpm_pos : Γ ⊢[PRAAx] le one (pw p m)) (hpm_dvd_q : Γ ⊢[PRAAx] dvd (pw p m) q)
    (prev_jet : Γ ⊢[PRAAx] jetScale (pw p m) a D one B ≐ jetZero (pw p m) a D) :
    let H := exactDivTable q a (pw p m) D B
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift (pw p m)) (entry (Syn.shift H) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))) := by
  intro H
  dsimp only [H]
  ipra_enter [hj] with [posp, posq, hpm_pos, hpm_dvd_q, prev_jet]
    using [subst_exactDivTable, subst_coeffScale, subst_jetScale, subst_jetZero, subst_entry, pw]
  ipra_scope j sh Δ shifting [q, a, p, m, D, B]
  have hprev_j : Δ ⊢[PRAAx] coeffScale (pw p' m') a' one (entry B' j) ≐ coeffZero (pw p' m') a' :=
    (jet_scale_at (pw p' m') a' D' one B' j hj).eqSymm.eqTrans
      ((entry_congr prev_jet (.eqRefl j)).eqTrans (jet_zero_at (pw p' m') a' D' j hj))
  have hBj_div := exact_div_row_div q' a' p' m' B' j posp posq hpm_pos hpm_dvd_q hprev_j
  have hnorm : Δ ⊢[PRAAx] coeffScale q' a' one (coeffScale q' a' one (entry B' j)) ≐
      coeffScale q' a' one (entry B' j) :=
    coeff_scale_one_scale q' a' one (entry B' j) posq
  refine (scalar_right_congr q' a' (pw p' m')
    (exact_div_table_at q' a' (pw p' m') D' B' j hj)).eqTrans ?_
  exact exact_quotient q' a' (pw p' m') (coeffScale q' a' one (entry B' j)) hpm_pos hnorm hBj_div

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem tower_e_images_exact_div_scale (q F R S W a D B H pm : PTm n)
    (posq : Γ ⊢[PRAAx] le one q)
    (hEX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift pm) (entry (Syn.shift H) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0)))) :
    Γ ⊢[PRAAx] towerEImages q F R S W a D B ≐ towerEImages q F R S W a D (jetScale q a D pm H) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [posq]
    using [subst_towerEImages, subst_jetScale, subst_entry, subst_coeffScale]
  ipra_scope j sh Δ shifting [q, F, R, S, W, a, D, B, H, pm]
  have hEX_j : Δ ⊢[PRAAx] coeffScale q' a' pm' (entry H' j) ≐ coeffScale q' a' one (entry B' j) :=
    hEX.allOpen.wk.impE hj
  refine (tower_e_images_at q' F' R' S' W' a' D' B' j hj).eqTrans ?_
  refine ((monic_eval_reduced q' F' R' S' W' a' (entry B' j) posq).eqSymm.eqTrans
    ((monic_eval_scale q' F' R' S' W' a' one (entry B' j) posq).eqSymm.eqTrans
      (monic_eval_congr q' F' R' S' W' a' hEX_j.eqSymm))).eqTrans ?_
  exact (monic_eval_congr q' F' R' S' W' a'
    (jet_scale_at q' a' D' pm' H' j hj).eqSymm).eqTrans
    (tower_e_images_at q' F' R' S' W' a' D' (jetScale q' a' D' pm' H') j hj).eqSymm

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem tower_e_zero_pow_mul_div_p (p k F m Z : PTm n)
    (posp : Γ ⊢[PRAAx] le one p) (posq : Γ ⊢[PRAAx] le one (pw p k))
    (hm : Γ ⊢[PRAAx] lt m k)
    (hsc_Z : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p m) Z ≐ coeffZero (pw p k) F) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift p) (entry (Syn.shift Z) (var 0))) := by
  ipra_enter [hl] with [posp, posq, hm, hsc_Z] using [subst_entry, pw]
  ipra_scope l sh Δ shifting [p, k, F, m, Z]
  let q' := pw p' k'
  let t := monus k' m'
  have hm_le_k : Δ ⊢[PRAAx] le m' k' := le_trans (le_succ_self m') hm
  have ht1 : Δ ⊢[PRAAx] le one t := Common.one_le_monus_of_lt _ _ hm
  have hmt : Δ ⊢[PRAAx] m' + t ≐ k' := (eq_add_of_le hm_le_k).eqSymm
  have hmul_q : Δ ⊢[PRAAx] pw p' m' * pw p' t ≐ q' :=
    (pw_add p' m' t).eqSymm.eqTrans (congrAp2 powF hmt (.eqRefl p'))
  have hdvd_q := dvd_of_scale_one_zero q' F' (coeffScale q' F' (pw p' m') Z') l posq
    ((coeff_scale_one_scale q' F' (pw p' m') Z' posq).eqTrans hsc_Z) hl
  have hrem_mul : Δ ⊢[PRAAx] rem (pw p' m' * entry Z' l) q' ≐ zero := by
    have hes : Δ ⊢[PRAAx] entry (coeffScale q' F' (pw p' m') Z') l ≐
        rem (pw p' m' * entry Z' l) q' := by
      rw [CoordinateCoefficients.coordinate_scale]
      exact scalar_vector_at q' F' (pw p' m') Z' l hl
    exact (remdvd (Common.pos_of_one_le posq) (Common.pos_of_one_le posq)
      (dvd_self' (Common.pos_of_one_le posq))).eqSymm.eqTrans
      ((congrAp2 remF hes.eqSymm (.eqRefl q')).eqTrans hdvd_q)
  have h_dvd_mul : Δ ⊢[PRAAx] dvd (pw p' m' * pw p' t) (pw p' m' * entry Z' l) :=
    dvd_congr_left hmul_q.eqSymm hrem_mul
  have h_dvd_t : Δ ⊢[PRAAx] dvd (pw p' t) (entry Z' l) :=
    dvd_cancel (Common.pos_of_one_le (pw_one_le posp m'))
      (Common.pos_of_one_le (pw_one_le posp t)) h_dvd_mul
  have hp_dvd_t : Δ ⊢[PRAAx] dvd p' (pw p' t) :=
    dvd_congr_left (pw_one p') (pw_dvd_pw (Common.pos_of_one_le posp) ht1)
  exact dvd_trans_all hp_dvd_t h_dvd_t

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem tower_e_lift_row (p q a m B H j : PTm n)
    (posp : Γ ⊢[PRAAx] le one p) (posq : Γ ⊢[PRAAx] le one q)
    (hpsm_dvd_q : Γ ⊢[PRAAx] dvd (pw p (succ m)) q)
    (hHj_0 : Γ ⊢[PRAAx] coeffScale p a one (entry H j) ≐ coeffZero p a)
    (hEX_j : Γ ⊢[PRAAx] coeffScale q a (pw p m) (entry H j) ≐ coeffScale q a one (entry B j)) :
    Γ ⊢[PRAAx] coeffScale (pw p (succ m)) a one (entry B j) ≐ coeffZero (pw p (succ m)) a := by
  refine scale_one_zero_of_dvd (pw p (succ m)) a (entry B j) (pw_one_le posp (succ m)) ?_
  ipra_enter [hi] with [posp, posq, hpsm_dvd_q, hHj_0, hEX_j] using [subst_entry, pw]
  ipra_scope i sh Δ shifting [p, q, a, m, B, H, j]
  have hHji_div : Δ ⊢[PRAAx] dvd p' (entry (entry H' j') i) :=
    dvd_of_scale_one_zero p' a' (entry H' j') i posp hHj_0 hi
  have hrem_BH : Δ ⊢[PRAAx]
      rem (entry (entry B' j') i) q' ≐ rem (pw p' m' * entry (entry H' j') i) q' := by
    have eB : Δ ⊢[PRAAx] entry (coeffScale q' a' one (entry B' j')) i ≐
        rem (one * entry (entry B' j') i) q' := by
      rw [CoordinateCoefficients.coordinate_scale]
      exact scalar_vector_at q' a' one (entry B' j') i hi
    have eH : Δ ⊢[PRAAx] entry (coeffScale q' a' (pw p' m') (entry H' j')) i ≐
        rem (pw p' m' * entry (entry H' j') i) q' := by
      rw [CoordinateCoefficients.coordinate_scale]
      exact scalar_vector_at q' a' (pw p' m') (entry H' j') i hi
    exact (congrAp2 remF (one_mul _).eqSymm (.eqRefl q')).eqTrans
      (eB.eqSymm.eqTrans ((entry_congr hEX_j.eqSymm (.eqRefl i)).eqTrans eH))
  have hpsm_pos := Common.pos_of_one_le (pw_one_le posp (succ m'))
  have hmul_eq : Δ ⊢[PRAAx] pw p' m' * entry (entry H' j') i ≐
      pw p' (succ m') * quo (entry (entry H' j') i) p' :=
    (congrMul (.eqRefl (pw p' m')) (eq_of_dvd' (Common.pos_of_one_le posp) hHji_div)).eqTrans
      ((mul_assoc (Γ := Δ) (pw p' m') p' (quo (entry (entry H' j') i) p')).eqSymm.eqTrans
        (congrMul (pw_succ p' m').eqSymm (.eqRefl _)))
  have hdvd_mul : Δ ⊢[PRAAx] dvd (pw p' (succ m')) (pw p' m' * entry (entry H' j') i) :=
    dvd_of_eq' hpsm_pos hmul_eq
  exact (remdvd hpsm_pos (Common.pos_of_one_le posq) hpsm_dvd_q).eqSymm.eqTrans
    ((congrAp2 remF hrem_BH (.eqRefl _)).eqTrans
      ((remdvd hpsm_pos (Common.pos_of_one_le posq) hpsm_dvd_q).eqTrans hdvd_mul))

private theorem tower_e_unique_zero_step (p k F N A D a R S T U0 X W C B m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (hz : Γ ⊢[PRAAx] towerEEval (pw p k) F R S W X a D B ≐ coeffZero (pw p k) F)
    (hm : Γ ⊢[PRAAx] lt m k)
    (prev_jet : Γ ⊢[PRAAx] jetScale (pw p m) a D one B ≐ jetZero (pw p m) a D) :
    Γ ⊢[PRAAx] jetScale (pw p (succ m)) a D one B ≐ jetZero (pw p (succ m)) a D := by
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le posp k
  have hF1 := le_trans Common.one_le_two hF
  have hmk : Γ ⊢[PRAAx] le m k := le_trans (le_succ_self m) hm
  let H := exactDivTable (pw p k) a (pw p m) D B
  have hpm_dvd_q : Γ ⊢[PRAAx] dvd (pw p m) (pw p k) := pw_dvd_pw (Common.pos_of_one_le posp) hmk
  have hpsm_dvd_q : Γ ⊢[PRAAx] dvd (pw p (succ m)) (pw p k) := pw_dvd_pw (Common.pos_of_one_le posp) hm
  have hpm_pos : Γ ⊢[PRAAx] le one (pw p m) := pw_one_le posp m
  have hEX_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift (pw p k)) (Syn.shift a) (Syn.shift (pw p m)) (entry (Syn.shift H) (var 0)) ≐
        coeffScale (Syn.shift (pw p k)) (Syn.shift a) one (entry (Syn.shift B) (var 0))) :=
    exact_div_table_div (pw p k) a p m D B posp posq hpm_pos hpm_dvd_q prev_jet
  let Z := towerEEval (pw p k) F R S W X a D H
  have him_sc := tower_e_images_exact_div_scale (pw p k) F R S W a D B H (pw p m) posq hEX_all
  have hsc_Z : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p m) Z ≐ coeffZero (pw p k) F :=
    (scalar_right_congr (pw p k) F (pw p m) (.eqRefl Z)).eqTrans
      ((tower_e_eval_scale (pw p k) F R S W X a D (pw p m) H posq hF1).eqSymm.eqTrans
        ((tower_eval_congr (pw p k) F R S (.eqRefl X) (.eqRefl D) him_sc.eqSymm).eqTrans hz))
  have hZ_div_p := tower_e_zero_pow_mul_div_p p k F m Z posp posq hm hsc_Z
  let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
  have hZp0 : Γ ⊢[PRAAx] coeffScale p F one Z ≐ coeffZero p F :=
    scale_one_zero_of_dvd p F Z posp hZ_div_p
  have hres_Z := resid_zero_of_mod_p p F F rD T (basis p F one) Z hp hF1 hZp0
  have hH_mod_p := tower_e_zero_mod_p_of_res p k F N A D a R S T U0 X W C H
    hp hk hF hD ha hFD size haN lead high hR hX hW hres_Z
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [posp, posq, hpsm_dvd_q] using [subst_jetScale, subst_jetZero, subst_entry, pw]
  ipra_scope j sh Δ shifting [p, k, a, m, D, B, H]
  let q' := pw p' k'
  have hHj_0 : Δ ⊢[PRAAx] coeffScale p' a' one (entry H' j) ≐ coeffZero p' a' := by
    simpa only [Δ, j, sh, p', a', B', H', Syn.shift, subst_coeffScale, subst_entry, subst_coeffZero]
      using hH_mod_p.allOpen.wk.impE hj
  have hEX_j : Δ ⊢[PRAAx]
      coeffScale q' a' (pw p' m') (entry H' j) ≐ coeffScale q' a' one (entry B' j) := by
    simpa only [Δ, j, sh, p', k', q', a', m', D', B', H', Syn.shift, subst_coeffScale, subst_entry,
      pw, subst_ap2] using hEX_all.allOpen.wk.impE hj
  have hrow := tower_e_lift_row p' q' a' m' B' H' j posp posq hpsm_dvd_q hHj_0 hEX_j
  exact (jet_scale_at (pw p' (succ m')) a' D' one B' j hj).eqTrans
    (hrow.eqTrans (jet_zero_at (pw p' (succ m')) a' D' j hj).eqSymm)

/-- `ℤ/p^k` uniqueness of zero: if `towerEEval q F R S W X a D B ≐ coeffZero q F` in `𝒜'`,
then every `E`-digit `B j` (`j < D`) is `coeffZero q a` in `E`. -/
theorem tower_e_unique_zero (p k F N A D a R S T U0 X W C B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (hz : Γ ⊢[PRAAx] towerEEval (pw p k) F R S W X a D B ≐ coeffZero (pw p k) F) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift (pw p k)) (Syn.shift a) one (entry (Syn.shift B) (var 0)) ≐
        coeffZero (Syn.shift (pw p k)) (Syn.shift a)) := by
  have himp (m : PTm n) : Γ ⊢[PRAAx] le m k ⟶ jetScale (pw p m) a D one B ≐ jetZero (pw p m) a D := by
    ipra_induct m using [subst_jetScale, subst_jetZero, pw]
    · ipra_enter [_hm]
      ipra_rw [pw_zero] using [subst_jetScale, subst_jetZero]
      exact jet_scale_one_zero_mod_one a D B
    · ipra_step [ih] with [hp, hk, hF, hD, ha, hFD, size, haN, lead, high, hR, hX, hW, hz]
        using [subst_jetScale, subst_jetZero, pw]
      ipra_enter [hm'] with [ih, hp, hk, hF, hD, ha, hFD, size, haN, lead, high, hR, hX, hW, hz]
        using [subst_jetScale, subst_jetZero, pw]
      ipra_scope m' sh Δ shifting [p, k, F, N, A, D, a, R, S, T, U0, X, W, C, B]
      have prev_jet := ih.impE (le_trans (le_succ_self m') hm')
      exact tower_e_unique_zero_step p' k' F' N' A' D' a' R' S' T' U0' X' W' C' B' m'
        hp hk hF hD ha hFD size haN lead
        (by simpa [sh, N', a', p', k', A', Syn.shift, Syn.subst_subst, Syn.subst_var,
          Syn.up, subst_entry, subst_lt, pw, subst_ap2] using high)
        hR hX hW hz hm' prev_jet
  exact rows_zero_of_jet_scale_zero (pw p k) a D B ((himp k).impE (le_refl k))

/-- Uniqueness of `E`-basis coordinates modulo `q = p^k`. -/
theorem tower_e_unique (p k F N A D a R S T U0 X W C B₁ B₂ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (hEq : Γ ⊢[PRAAx] towerEEval (pw p k) F R S W X a D B₁ ≐
      towerEEval (pw p k) F R S W X a D B₂) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift (pw p k)) (Syn.shift a) one (entry (Syn.shift B₁) (var 0)) ≐
        coeffScale (Syn.shift (pw p k)) (Syn.shift a) one (entry (Syn.shift B₂) (var 0))) := by
  let q := pw p k
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hF1 := le_trans Common.one_le_two hF
  let B := jetAdd q a D B₁ (jetScale q a D (pred q) B₂)
  have hz : Γ ⊢[PRAAx] towerEEval q F R S W X a D B ≐ coeffZero q F := by
    refine (tower_e_eval_add q F R S W X a D B₁ (jetScale q a D (pred q) B₂) posq).eqTrans ?_
    refine (sum_congr q F hEq (tower_e_eval_scale q F R S W X a D (pred q) B₂ posq hF1)).eqTrans ?_
    exact coeff_sub_self_of_red q F (towerEEval q F R S W X a D B₂) posq
      (tower_e_eval_reduced q F R S W X a D B₂ posq)
  have hu := tower_e_unique_zero p k F N A D a R S T U0 X W C B
    hp hk hF hD ha hFD size haN lead high hR hX hW hz
  ipra_enter [hj] with [hp] using [subst_coeffScale, subst_entry, pw]
  ipra_scope j sh Δ shifting [p, k, a, D, B₁, B₂]
  let q' := pw p' k'
  have posp : Δ ⊢[PRAAx] le one p' := le_trans Common.one_le_two hp
  have posq : Δ ⊢[PRAAx] le one q' := pw_one_le posp k'
  have huj : Δ ⊢[PRAAx] coeffScale q' a' one (coeffAdd q' a' (entry B₁' j) (coeffScale q' a' (pred q') (entry B₂' j))) ≐
      coeffZero q' a' := by
    have hu_raw : Δ ⊢[PRAAx] coeffScale q' a' one (entry (jetAdd q' a' D' B₁' (jetScale q' a' D' (pred q') B₂')) j) ≐
        coeffZero q' a' := by
      simpa only [Δ, j, sh, p', k', q', a', D', B₁', B₂', Syn.shift, B, q,
        subst_jetAdd, subst_jetScale, PTm.subst_pred, subst_coeffScale, subst_entry, subst_coeffZero,
        pw, subst_ap2] using hu.allOpen.wk.impE hj
    exact (scalar_right_congr q' a' one
      ((jet_add_at q' a' D' B₁' (jetScale q' a' D' (pred q') B₂') j hj).eqTrans
        (sum_congr q' a' (.eqRefl _) (jet_scale_at q' a' D' (pred q') B₂' j hj))).eqSymm).eqTrans hu_raw
  have hsub0 : Δ ⊢[PRAAx] coeffSub q' a' (coeffScale q' a' one (entry B₁' j))
      (coeffScale q' a' one (entry B₂' j)) ≐ coeffZero q' a' := by
    have heq_neg : Δ ⊢[PRAAx] coeffScale q' a' (pred q') (entry B₂' j) ≐
        coeffScale q' a' (pred q') (coeffScale q' a' one (entry B₂' j)) :=
      ((scale_mul q' a' (pred q') one (entry B₂' j) posq).eqTrans
        (scale_scalar_congr q' a' (entry B₂' j)
          ((mul_comm (pred q') one).eqTrans (one_mul (pred q'))))).eqSymm
    have h1 := (scalar_sum_vec q' a' one (entry B₁' j)
      (coeffScale q' a' (pred q') (entry B₂' j)) posq).eqSymm.eqTrans huj
    have h_rhs_eq : Δ ⊢[PRAAx] coeffScale q' a' one (coeffScale q' a' (pred q') (entry B₂' j)) ≐
        coeffScale q' a' (pred q') (coeffScale q' a' one (entry B₂' j)) :=
      (coeff_scale_one_scale q' a' (pred q') (entry B₂' j) posq).eqTrans heq_neg
    exact (sum_congr q' a' (.eqRefl _) h_rhs_eq).eqSymm.eqTrans h1
  exact coeff_eq_of_sub_zero_of_red q' a'
    (coeffScale q' a' one (entry B₁' j)) (coeffScale q' a' one (entry B₂' j))
    posq (coeff_scale_one_scale q' a' one _ posq) (coeff_scale_one_scale q' a' one _ posq) hsub0

/-- Round-trip: `towerEDigits ... (towerEEval ... B)` recovers every reduced `E`-digit of `B`. -/
theorem tower_e_digits_eval (p k F N A D a R S S₂ T U0 Y X W C B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0) :
    let q := pw p k
    let c := towerEEval q F R S W X a D B
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift (towerEDigits q F R S Y X C N A D a S₂ U0 p c k)) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))) := by
  intro q c
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have hexp := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c
    hq hF hR' hD hFD size hG hX' hY hW' root
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerEDigits q F R S Y X C N A D a S₂ U0 p c k) ≐
      towerEEval q F R S W X a D B :=
    hexp.eqTrans (tower_e_eval_reduced q F R S W X a D B posq)
  have hu := tower_e_unique p k F N A D a R S T U0 X W C
    (towerEDigits q F R S Y X C N A D a S₂ U0 p c k) B
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hred := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c k posq
  ipra_enter [hj]
  simpa only [q, c, Syn.shift, subst_towerEDigits, subst_coeffScale, subst_entry, pw, subst_ap2]
    using (hred.allOpen.wk.impE hj).eqSymm.eqTrans (hu.allOpen.wk.impE hj)

end TowerEBasisUniqueness

#print axioms tower_e_image_residue
#print axioms tower_e_zero_mod_p_of_res
#print axioms tower_e_zero_mod_p
#print axioms tower_e_unique_zero
#print axioms tower_e_unique
#print axioms tower_e_digits_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
