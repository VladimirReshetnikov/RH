import IPRADerivations.Algebra.FiniteSeries.TowerEUniqueness
import IPRADerivations.Algebra.FiniteSeries.TowerProduct
import IPRADerivations.Algebra.FiniteSeries.BinomialMap

/-! # Ring Isomorphism `E[X]/(X^D - p u_E) ≅ 𝒜'` and `X`-Carry Rule

This module establishes the multiplicative isomorphism between the tower quotient
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` (`q = p^k`, `F = D · a`, `X = f₀(Y)`) and `E[X]/(X^D - p u_E)`
over `E = (ℤ/q)[w]/(f₀)`:
- functorial transport of `towerMul` along any `coeffHom` (`jet_map_tower_mul`),
- `E`-action and product compatibility (`tower_e_eval_act`, `tower_e_eval_mul`),
- full `E`-algebra isomorphism on `towerEDigits` (`tower_e_digits_add`, `tower_e_digits_scale`,
  `tower_e_digits_act`, `tower_e_digits_mul`),
- explicit `X`-carry shift rules (`towerShiftX`, `tower_e_eval_shift_X`, `tower_e_digits_mul_X`,
  `tower_e_digits_mul_X_general`).

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded
  packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open MonicCoefficients (monic_unit_action)

section TowerRingIsomorphism

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_scale_at (q a D A t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift A) (var 0)) ≐
        entry (Syn.shift A) (var 0)))
    (ht : Γ ⊢[PRAAx] lt t D) :
    Γ ⊢[PRAAx] coeffScale q a one (entry A t) ≐ entry A t := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_coeffScale, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h'
  exact h'.impE ht

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_scale_eq_at (q a D A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift A) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))))
    (ht : Γ ⊢[PRAAx] lt t D) :
    Γ ⊢[PRAAx] coeffScale q a one (entry A t) ≐ coeffScale q a one (entry B t) := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_coeffScale, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h'
  exact h'.impE ht

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_scale_shift (q a D A : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift A) (var 0)) ≐
        entry (Syn.shift A) (var 0))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift D)) ⟶
      coeffScale (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a)) one
        (entry (Syn.shift (Syn.shift A)) (var 0)) ≐
        entry (Syn.shift (Syn.shift A)) (var 0)) := by
  simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
    subst_entry, subst_coeffScale, subst_lt] using h.shift

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_scale_eq_shift (q a D A B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift A) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0)))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift D)) ⟶
      coeffScale (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a)) one
        (entry (Syn.shift (Syn.shift A)) (var 0)) ≐
        coeffScale (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a)) one
          (entry (Syn.shift (Syn.shift B)) (var 0))) := by
  simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
    subst_entry, subst_coeffScale, subst_lt] using h.shift

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem jet_map_cut_above (f : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x D A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap f (D + D) x (cutAbove q₁ F₁ (D + D) A D) ≐
      cutAbove q₂ F₂ (D + D) (jetMap f D x A) D := by
  refine packed_vectors_eq_of_entries (D + D) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hi] with [hom] using [subst_jetMap, subst_cutAbove, subst_coeffHom]
  ipra_scope i sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, D, A]
  ipra_cases (lt_or_le i D') as [hlo, hhi] with [hom, hi]
  · refine (jet_map_at f (D' + D') x' _ i hi).eqTrans ?_
    refine (congrInst2 f (cut_above_keep q₁' F₁' (D' + D') A' D' i hi hlo) (.eqRefl x')).eqTrans ?_
    refine (jet_map_at f D' x' A' i hlo).eqSymm.eqTrans ?_
    exact (cut_above_keep q₂' F₂' (D' + D') (jetMap f D' x' A') D' i hi hlo).eqSymm
  · refine (jet_map_at f (D' + D') x' _ i hi).eqTrans ?_
    refine (congrInst2 f ((cut_above_at q₁' F₁' (D' + D') A' D' i hi).eqTrans
      (select_one _ _ _ (eqb_of_eq hhi))) (.eqRefl x')).eqTrans ?_
    refine hom.andE₁.eqTrans ?_
    exact ((cut_above_at q₂' F₂' (D' + D') (jetMap f D' x' A') D' i hi).eqTrans
      (select_one _ _ _ (eqb_of_eq hhi))).eqSymm

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem jet_map_tower_convolution (f : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x D A B : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap f (D + D) x (towerConvolution q₁ F₁ R₁ S₁ D A B) ≐
      towerConvolution q₂ F₂ R₂ S₂ D (jetMap f D x A) (jetMap f D x B) := by
  unfold towerConvolution
  exact (jet_map_mul f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x (D + D)
    (cutAbove q₁ F₁ (D + D) A D) (cutAbove q₁ F₁ (D + D) B D) hom).eqTrans
    (jet_mul_congr q₂ F₂ R₂ S₂ (D + D)
      (jet_map_cut_above f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x D A hom)
      (jet_map_cut_above f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x D B hom))

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Transport `towerMul` along any `coeffHom`. -/
theorem jet_map_tower_mul (f : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x p D u A B : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le one q₁) (hq₂ : Γ ⊢[PRAAx] le one q₂)
    (hom : Γ ⊢[PRAAx] coeffHom f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap f D x (towerMul q₁ F₁ R₁ S₁ p D u A B) ≐
      towerMul q₂ F₂ R₂ S₂ p D (inst2 f u x) (jetMap f D x A) (jetMap f D x B) := by
  have hconv := jet_map_tower_convolution f q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x D A B hom
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hq₁, hq₂, hom, hconv]
    using [subst_jetMap, subst_towerMul, subst_inst2, subst_coeffHom, subst_towerConvolution]
  ipra_scope j sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, p, D, u, A, B]
  let C₁' := towerConvolution q₁' F₁' R₁' S₁' D' A' B'
  let C₂' := towerConvolution q₂' F₂' R₂' S₂' D' (jetMap f D' x' A') (jetMap f D' x' B')
  have hj2 : Δ ⊢[PRAAx] lt j (D' + D') := lt_of_lt_of_le hj (le_add_right D' D')
  have hDj : Δ ⊢[PRAAx] lt (D' + j) (D' + D') :=
    le_congr (add_succ D' j) (.eqRefl _) (add_le_add_left D' hj)
  have hc_low : Δ ⊢[PRAAx] inst2 f (entry C₁' j) x' ≐ entry C₂' j :=
    (jet_map_at f (D' + D') x' C₁' j hj2).eqSymm.eqTrans (entry_congr hconv (.eqRefl j))
  have hc_hi : Δ ⊢[PRAAx] inst2 f (entry C₁' (D' + j)) x' ≐ entry C₂' (D' + j) :=
    (jet_map_at f (D' + D') x' C₁' (D' + j) hDj).eqSymm.eqTrans (entry_congr hconv (.eqRefl (D' + j)))
  refine (jet_map_at f D' x' (towerMul q₁' F₁' R₁' S₁' p' D' u' A' B') j hj).eqTrans ?_
  refine (congrInst2 f (tower_mul_at q₁' F₁' R₁' S₁' p' D' u' A' B' j hj) (.eqRefl x')).eqTrans ?_
  refine (coeff_map_add f q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x'
    (entry C₁' j) (coeffMul q₁' F₁' R₁' S₁' (coeffScale q₁' F₁' p' u') (entry C₁' (D' + j))) hom).eqTrans ?_
  have hright : Δ ⊢[PRAAx]
      inst2 f (coeffMul q₁' F₁' R₁' S₁' (coeffScale q₁' F₁' p' u') (entry C₁' (D' + j))) x' ≐
      coeffMul q₂' F₂' R₂' S₂' (coeffScale q₂' F₂' p' (inst2 f u' x')) (entry C₂' (D' + j)) := by
    refine (congrInst2 f (coeff_scalar_left q₁' F₁' R₁' S₁' p' u' (entry C₁' (D' + j)) hq₁) (.eqRefl x')).eqTrans ?_
    refine (coeff_map_scaled_product f q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' p' u' (entry C₁' (D' + j))
      hq₁ hq₂ hom).eqTrans ?_
    refine (coeff_scalar_left q₂' F₂' R₂' S₂' p' (inst2 f u' x') _ hq₂).eqSymm.eqTrans ?_
    exact mul_pair_congr q₂' F₂' R₂' S₂' (.eqRefl _) hc_hi
  exact (sum_congr q₂' F₂' hc_low hright).eqTrans
    (tower_mul_at q₂' F₂' R₂' S₂' p' D' (inst2 f u' x') (jetMap f D' x' A') (jetMap f D' x' B') j hj).eqSymm

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Action of an `E`-scalar `e` via `towerEEval`. -/
theorem tower_e_eval_act (q F R S R0 S0 W X a D e M : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a)) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (jetAct q a R0 S0 D e M) ≐
      coeffMul q F R S (packedEval q F R S W a e) (towerEEval q F R S W X a D M) := by
  have him : Γ ⊢[PRAAx]
      towerEImages q F R S W a D (jetAct q a R0 S0 D e M) ≐
      jetAct q F R S D (packedEval q F R S W a e) (towerEImages q F R S W a D M) := by
    refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hj] with [hom] using [subst_towerEImages, subst_jetAct, subst_packedEvalData, subst_coeffMul]
    ipra_scope j sh Δ shifting [q, F, R, S, R0, S0, W, a, D, e, M]
    refine (tower_e_images_at q' F' R' S' W' a' D' (jetAct q' a' R0' S0' D' e' M') j hj).eqTrans ?_
    refine (monic_eval_congr q' F' R' S' W' a' (jet_act_at q' a' R0' S0' D' e' M' j hj)).eqTrans ?_
    refine ((monic_eval_at q' F' R' S' W' a' (coeffMul q' a' R0' S0' e' (entry M' j))).eqSymm.eqTrans
      (coeff_map_mul packedEvalBody q' a' R0' S0' q' F' R' S' (packedEvalData q' F' R' S' W' a')
        e' (entry M' j) hom)).eqTrans ?_
    refine (mul_pair_congr q' F' R' S'
      (monic_eval_at q' F' R' S' W' a' e')
      ((monic_eval_at q' F' R' S' W' a' (entry M' j)).eqTrans
        (tower_e_images_at q' F' R' S' W' a' D' M' j hj).eqSymm)).eqTrans ?_
    exact (jet_act_at q' F' R' S' D' (packedEval q' F' R' S' W' a' e')
      (towerEImages q' F' R' S' W' a' D' M') j hj).eqSymm
  exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl D) him).eqTrans
    (tower_eval_act q F R S X D (packedEval q F R S W a e) (towerEImages q F R S W a D M) hq hF hR)

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Multiplicativity of `towerEEval` with respect to `towerMul` when `X^D = p · ι(uE)`. -/
theorem tower_e_eval_mul (q F R S R0 S0 W X p a D U0 uE M₁ M₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hu : Γ ⊢[PRAAx] packedEval q F R S W a uE ≐ U0)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerMul q a R0 S0 p D uE M₁ M₂) ≐
      coeffMul q F R S (towerEEval q F R S W X a D M₁) (towerEEval q F R S W X a D M₂) := by
  have pos := le_trans Common.one_le_two hq
  have hmap := jet_map_tower_mul packedEvalBody q a R0 S0 q F R S
    (packedEvalData q F R S W a) p D uE M₁ M₂ pos pos hom
  have hu' : Γ ⊢[PRAAx] inst2 packedEvalBody uE (packedEvalData q F R S W a) ≐ U0 :=
    (monic_eval_at q F R S W a uE).eqTrans hu
  have hmul : Γ ⊢[PRAAx] towerEImages q F R S W a D (towerMul q a R0 S0 p D uE M₁ M₂) ≐
      towerMul q F R S p D U0 (towerEImages q F R S W a D M₁) (towerEImages q F R S W a D M₂) := by
    refine hmap.eqTrans ?_
    ipra_rw [hu'] using [subst_towerMul]
  exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl D) hmul).eqTrans
    (tower_eval_mul q F R S X p D U0 _ _ hq hF hR root)

/-- Additivity of `towerEDigits` in `𝒜'`. -/
theorem tower_e_digits_add (p k F N A D a R S S₂ T U0 Y X W C c₁ c₂ : PTm n)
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
    let d₁ := towerEDigits q F R S Y X C N A D a S₂ U0 p c₁ k
    let d₂ := towerEDigits q F R S Y X C N A D a S₂ U0 p c₂ k
    let dsum := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffAdd q F c₁ c₂) k
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dsum) (var 0) ≐ entry (Syn.shift (jetAdd q a D d₁ d₂)) (var 0)) := by
  intro q d₁ d₂ dsum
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
  have e1 := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c₁ hq hF hR' hD hFD size hG hX' hY hW' root
  have e2 := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c₂ hq hF hR' hD hFD size hG hX' hY hW' root
  have es := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffAdd q F c₁ c₂)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dsum ≐
      towerEEval q F R S W X a D (jetAdd q a D d₁ d₂) := by
    refine es.eqTrans ?_
    refine ((scalar_sum_vec q F one c₁ c₂ posq).eqTrans (sum_congr q F e1.eqSymm e2.eqSymm)).eqTrans ?_
    exact (tower_e_eval_add q F R S W X a D d₁ d₂ posq).eqSymm
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dsum (jetAdd q a D d₁ d₂)
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hr1 := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c₁ k posq
  have hr2 := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c₂ k posq
  have hrs := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffAdd q F c₁ c₂) k posq
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [q, a, D, d₁, d₂, dsum]
  have posq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
  have hrj1 := all_scale_at q' a' D' d₁' j (all_scale_shift q a D d₁ hr1).wk hj
  have hrj2 := all_scale_at q' a' D' d₂' j (all_scale_shift q a D d₂ hr2).wk hj
  have hrjs := all_scale_at q' a' D' dsum' j (all_scale_shift q a D dsum hrs).wk hj
  have huj := all_scale_eq_at q' a' D' dsum' (sh (jetAdd q a D d₁ d₂)) j
    (all_scale_eq_shift q a D dsum (jetAdd q a D d₁ d₂) hu).wk hj
  dsimp only [sh] at huj
  rw [Syn.shift, subst_jetAdd] at huj
  have hadd_red : Δ ⊢[PRAAx] coeffScale q' a' one (entry (jetAdd q' a' D' d₁' d₂') j) ≐
      entry (jetAdd q' a' D' d₁' d₂') j :=
    (scalar_right_congr q' a' one (jet_add_at q' a' D' d₁' d₂' j hj)).eqTrans
      ((coeff_scale_one_add q' a' (entry d₁' j) (entry d₂' j) posq' hrj1 hrj2).eqTrans
        (jet_add_at q' a' D' d₁' d₂' j hj).eqSymm)
  exact hrjs.eqSymm.eqTrans (huj.eqTrans hadd_red)

/-- `ℤ/q`-scalar linearity of `towerEDigits`. -/
theorem tower_e_digits_scale (p k F N A D a R S S₂ T U0 Y X W C s c : PTm n)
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
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dsc := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffScale q F s c) k
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dsc) (var 0) ≐ entry (Syn.shift (jetScale q a D s d)) (var 0)) := by
  intro q d dsc
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR' hD hFD size hG hX' hY hW' root
  have esc := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffScale q F s c)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dsc ≐
      towerEEval q F R S W X a D (jetScale q a D s d) := by
    refine esc.eqTrans ?_
    refine ((coeff_scale_one_scale q F s c posq).eqTrans
      (((scale_mul q F s one c posq).eqTrans
        (scale_scalar_congr q F c (Common.mul_one_right s))).eqSymm.eqTrans
          (scalar_right_congr q F s ed.eqSymm))).eqTrans ?_
    exact (tower_e_eval_scale q F R S W X a D s d posq hF1).eqSymm
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dsc (jetScale q a D s d)
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hrs := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffScale q F s c) k posq
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [q, a, D, d, dsc, s]
  have posq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
  have hrjs := all_scale_at q' a' D' dsc' j (all_scale_shift q a D dsc hrs).wk hj
  have huj := all_scale_eq_at q' a' D' dsc' (sh (jetScale q a D s d)) j
    (all_scale_eq_shift q a D dsc (jetScale q a D s d) hu).wk hj
  dsimp only [sh] at huj
  rw [Syn.shift, subst_jetScale] at huj
  have hsc_red : Δ ⊢[PRAAx] coeffScale q' a' one (entry (jetScale q' a' D' s' d') j) ≐
      entry (jetScale q' a' D' s' d') j :=
    (scalar_right_congr q' a' one (jet_scale_at q' a' D' s' d' j hj)).eqTrans
      ((coeff_scale_one_scale q' a' s' (entry d' j) posq').eqTrans
        (jet_scale_at q' a' D' s' d' j hj).eqSymm)
  exact hrjs.eqSymm.eqTrans (huj.eqTrans hsc_red)

/-- `E`-module scalar linearity of `towerEDigits`. -/
theorem tower_e_digits_act (p k F N A D a R S R0 S0 S₂ T U0 Y X W C e c : PTm n)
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
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a)) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dact := towerEDigits q F R S Y X C N A D a S₂ U0 p
      (coeffMul q F R S (packedEval q F R S W a e) c) k
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dact) (var 0) ≐ entry (Syn.shift (jetAct q a R0 S0 D e d)) (var 0)) := by
  intro q d dact
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR' hD hFD size hG hX' hY hW' root
  have ea := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C
    (coeffMul q F R S (packedEval q F R S W a e) c) hq hF hR' hD hFD size hG hX' hY hW' root
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dact ≐
      towerEEval q F R S W X a D (jetAct q a R0 S0 D e d) := by
    refine ea.eqTrans ?_
    refine ((coeff_scalar_right q F R S one (packedEval q F R S W a e) c posq hF1).eqSymm.eqTrans
      (mul_pair_congr q F R S (.eqRefl _) ed.eqSymm)).eqTrans ?_
    exact (tower_e_eval_act q F R S R0 S0 W X a D e d hq hF1 hR' hom).eqSymm
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dact (jetAct q a R0 S0 D e d)
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hra := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p
    (coeffMul q F R S (packedEval q F R S W a e) c) k posq
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [q, a, R0, S0, D, e, d, dact]
  have posq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
  have hrja := all_scale_at q' a' D' dact' j (all_scale_shift q a D dact hra).wk hj
  have huj := all_scale_eq_at q' a' D' dact' (sh (jetAct q a R0 S0 D e d)) j
    (all_scale_eq_shift q a D dact (jetAct q a R0 S0 D e d) hu).wk hj
  dsimp only [sh] at huj
  rw [Syn.shift, subst_jetAct] at huj
  have hact_red : Δ ⊢[PRAAx] coeffScale q' a' one (entry (jetAct q' a' R0' S0' D' e' d') j) ≐
      entry (jetAct q' a' R0' S0' D' e' d') j :=
    (scalar_right_congr q' a' one (jet_act_at q' a' R0' S0' D' e' d' j hj)).eqTrans
      ((one_product q' a' R0' S0' e' (entry d' j) posq').eqTrans
        (jet_act_at q' a' R0' S0' D' e' d' j hj).eqSymm)
  exact hrja.eqSymm.eqTrans (huj.eqTrans hact_red)

/-- Multiplicativity of `towerEDigits`: digits of a product equal `towerMul` of digits. -/
theorem tower_e_digits_mul (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C c₁ c₂ : PTm n)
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
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0) :
    let q := pw p k
    let d₁ := towerEDigits q F R S Y X C N A D a S₂ U0 p c₁ k
    let d₂ := towerEDigits q F R S Y X C N A D a S₂ U0 p c₂ k
    let dmul := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S c₁ c₂) k
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dmul) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one
          (entry (Syn.shift (towerMul q a R0 S0 p D uE d₁ d₂)) (var 0))) := by
  intro q d₁ d₂ dmul
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have e1 := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c₁ hq hF hR' hD hFD size hG hX' hY hW' root
  have e2 := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c₂ hq hF hR' hD hFD size hG hX' hY hW' root
  have em := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffMul q F R S c₁ c₂)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have hmul_c : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S c₁ c₂) ≐
      coeffMul q F R S (coeffScale q F one c₁) (coeffScale q F one c₂) := by
    refine (coeff_scalar_left q F R S one c₁ c₂ posq).eqSymm.eqTrans ?_
    exact (one_product q F R S (coeffScale q F one c₁) c₂ posq).eqSymm.eqTrans
      (coeff_scalar_right q F R S one (coeffScale q F one c₁) c₂ posq hF1).eqSymm
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dmul ≐
      towerEEval q F R S W X a D (towerMul q a R0 S0 p D uE d₁ d₂) := by
    refine em.eqTrans ?_
    refine (hmul_c.eqTrans (mul_pair_congr q F R S e1.eqSymm e2.eqSymm)).eqTrans ?_
    exact (tower_e_eval_mul q F R S R0 S0 W X p a D U0 uE d₁ d₂ hq hF1 hR' hom huE root).eqSymm
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dmul (towerMul q a R0 S0 p D uE d₁ d₂)
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hrm := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S c₁ c₂) k posq
  ipra_enter [hj]
  simpa only [q, d₁, d₂, dmul, Syn.shift, subst_towerMul, subst_coeffScale, subst_entry, pw, subst_ap2]
    using (hrm.allOpen.wk.impE hj).eqSymm.eqTrans (hu.allOpen.wk.impE hj)

private def towerShiftXBody : PTm 2 :=
  let b := fstT (var 1)
  let q := fstT (fstT b)
  let a := sndT (fstT b)
  let r0s0 := sndT b
  let p := fstT (fstT (sndT (var 1)))
  let D := sndT (fstT (sndT (var 1)))
  let uEB := sndT (sndT (var 1))
  let head := coeffScale q a p (coeffMul q a (fstT r0s0) (sndT r0s0) (fstT uEB) (entry (sndT uEB) (pred D)))
  let tail := coeffScale q a one (entry (sndT uEB) (pred (var 0)))
  select (sg (var 0)) head tail

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Explicit `X`-carry shift on `E^D` for `X^D = p · ι(uE)`: row `0` becomes `p · uE · B_{D-1}`
and row `m + 1` becomes `B_m`. -/
def towerShiftX (q a R0 S0 p D uE B : PTm n) : PTm n :=
  sequence towerShiftXBody D (pairT (pairT (pairT q a) (pairT R0 S0)) (pairT (pairT p D) (pairT uE B)))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerShiftX [subst_sequence]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_x_zero (q a R0 S0 p D uE B : PTm n) (hD : Γ ⊢[PRAAx] lt zero D) :
    Γ ⊢[PRAAx] entry (towerShiftX q a R0 S0 p D uE B) zero ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry B (pred D))) := by
  refine (sequence_decode towerShiftXBody hD).eqTrans ?_
  ipra_eval [towerShiftXBody, subst_select, subst_coeffScale, subst_coeffMul, subst_entry]
  exact select_zero _ _ _ sg_zero

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_x_succ (q a R0 S0 p D uE B m : PTm n) (hm : Γ ⊢[PRAAx] lt (succ m) D) :
    Γ ⊢[PRAAx] entry (towerShiftX q a R0 S0 p D uE B) (succ m) ≐ coeffScale q a one (entry B m) := by
  refine (sequence_decode towerShiftXBody hm).eqTrans ?_
  ipra_eval [towerShiftXBody, subst_select, subst_coeffScale, subst_entry]
  refine (select_one _ _ _ (sg_succ m)).eqTrans ?_
  ipra_rw [pred_succ] using [subst_coeffScale, subst_entry]

omit [PackedMonicCoefficients] in
/-- Action of `towerShiftX` evaluates to multiplication by `X`. -/
theorem tower_e_eval_shift_X (q F R S R0 S0 W X p a D U0 uE B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hu : Γ ⊢[PRAAx] packedEval q F R S W a uE ≐ U0)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerShiftX q a R0 S0 p D uE B) ≐
      coeffMul q F R S X (towerEEval q F R S W X a D B) := by
  have pos := le_trans Common.one_le_two hq
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  have hD_1 : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  let shRows := towerEImages q F R S W a D (towerShiftX q a R0 S0 p D uE B)
  let bRows := towerEImages q F R S W a D B
  have hL_split : Γ ⊢[PRAAx] towerEval q F R S X D shRows ≐
      coeffAdd q F (towerEval q F R S X one shRows)
        (coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) shRows)) :=
    (tower_eval_congr q F R S (.eqRefl X) hD_1.eqSymm (.eqRefl shRows)).eqTrans
      (tower_eval_split q F R S X one (pred D) shRows hq hF hR)
  have hL_term0 : Γ ⊢[PRAAx] towerEval q F R S X one shRows ≐
      coeffScale q F p (coeffMul q F R S U0 (packedEval q F R S W a (entry B (pred D)))) := by
    refine (tower_eval_succ q F R S X zero shRows).eqTrans ?_
    refine (sum_congr q F (tower_eval_zero q F R S X shRows)
      (mul_pair_congr q F R S (coeff_power_zero q F R S X)
        ((tower_e_images_at q F R S W a D _ zero h0D).eqTrans
          (monic_eval_congr q F R S W a (tower_shift_x_zero q a R0 S0 p D uE B h0D))))).eqTrans ?_
    have hm1 : Γ ⊢[PRAAx] packedEval q F R S W a (coeffScale q a p (coeffMul q a R0 S0 uE (entry B (pred D)))) ≐
        coeffScale q F p (coeffMul q F R S U0 (packedEval q F R S W a (entry B (pred D)))) := by
      refine (monic_eval_scale q F R S W a p _ pos).eqTrans (scalar_right_congr q F p ?_)
      refine ((monic_eval_at q F R S W a _).eqSymm.eqTrans
        (coeff_map_mul packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a)
          uE (entry B (pred D)) hom)).eqTrans ?_
      exact mul_pair_congr q F R S ((monic_eval_at q F R S W a uE).eqTrans hu)
        (monic_eval_at q F R S W a (entry B (pred D)))
    have hunit : Γ ⊢[PRAAx]
        coeffMul q F R S (coeffUnit q F R S)
          (coeffScale q F p (coeffMul q F R S U0 (packedEval q F R S W a (entry B (pred D))))) ≐
        coeffScale q F p (coeffMul q F R S U0 (packedEval q F R S W a (entry B (pred D)))) :=
      (monic_unit_action q F R S _ hq hF hR).eqTrans (coeff_scale_one_scale q F p _ pos)
    exact (sum_congr q F (.eqRefl _) (mul_pair_congr q F R S (.eqRefl _) hm1)).eqTrans
      ((zero_add_product q F R S _ _ pos).eqTrans hunit)
  have hL_tail : Γ ⊢[PRAAx]
      coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) shRows) ≐
      coeffMul q F R S X (towerEval q F R S X (pred D) bRows) := by
    have heq_tails : Γ ⊢[PRAAx] towerTail q F R S X one (pred D) shRows ≐ towerEval q F R S X (pred D) bRows := by
      dsimp only [shRows, bRows]
      unfold towerEval towerTail
      refine fold_congr _ _ q F (pred D) _ _ ?_
      ipra_enter [hm] with [pos, hF, hD_1]
        using [subst_crossData, subst_towerEImages, subst_towerShiftX, subst_packedEvalData]
      ipra_scope m sh Δ shifting [q, F, R, S, R0, S0, W, X, p, a, D, uE, B]
      let shRows' := towerEImages q' F' R' S' W' a' D' (towerShiftX q' a' R0' S0' p' D' uE' B')
      let bRows' := towerEImages q' F' R' S' W' a' D' B'
      have hmD : Δ ⊢[PRAAx] lt (succ m) D' :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] one + succ m ≐ succ (succ m)) hD_1 (add_le_add_left one hm)
      have hmD0 : Δ ⊢[PRAAx] lt m D' := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl m)) (le_of_lt hmD)
      refine (tower_body_at q' F' R' S' X' shRows' one m).eqTrans ?_
      refine (mul_pair_congr q' F' R' S' (.eqRefl _) ?_).eqTrans
        (tower_summand q' F' R' S' X' bRows' m).eqSymm
      have hidx : Δ ⊢[PRAAx] one + m ≐ succ m := by ipra_ring
      refine (entry_congr (.eqRefl shRows') hidx).eqTrans ?_
      refine (tower_e_images_at q' F' R' S' W' a' D' (towerShiftX q' a' R0' S0' p' D' uE' B') (succ m) hmD).eqTrans ?_
      refine (monic_eval_congr q' F' R' S' W' a' (tower_shift_x_succ q' a' R0' S0' p' D' uE' B' m hmD)).eqTrans ?_
      refine ((monic_eval_scale q' F' R' S' W' a' one (entry B' m) pos).eqTrans
        (monic_eval_reduced q' F' R' S' W' a' (entry B' m) pos)).eqTrans ?_
      exact (tower_e_images_at q' F' R' S' W' a' D' B' m hmD0).eqSymm
    have hX1_act : Γ ⊢[PRAAx]
        coeffMul q F R S (coeffPower q F R S X one) (towerEval q F R S X (pred D) bRows) ≐
        coeffMul q F R S X (towerEval q F R S X (pred D) bRows) := by
      refine (mul_pair_congr q F R S
        ((coeff_power_succ q F R S X zero).eqTrans
          (mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl X))) (.eqRefl _)).eqTrans ?_
      refine (coeff_mul_assoc q F R S (coeffUnit q F R S) X _ hq hF hR).eqTrans ?_
      exact (monic_unit_action q F R S (coeffMul q F R S X _) hq hF hR).eqTrans
        (one_product q F R S X _ pos)
    exact (mul_pair_congr q F R S (.eqRefl _) heq_tails).eqTrans hX1_act
  have hR_split : Γ ⊢[PRAAx] towerEval q F R S X D bRows ≐
      coeffAdd q F (towerEval q F R S X (pred D) bRows)
        (coeffMul q F R S (coeffPower q F R S X (pred D)) (packedEval q F R S W a (entry B (pred D)))) :=
    (tower_eval_congr q F R S (.eqRefl X) (Common.pos_of_one_le hD) (.eqRefl bRows)).eqTrans
      ((tower_eval_succ q F R S X (pred D) bRows).eqTrans
        (sum_congr q F (.eqRefl _)
          (mul_pair_congr q F R S (.eqRefl _)
            (tower_e_images_at q F R S W a D B (pred D) (Common.pred_lt (Common.pos_of_one_le hD))))))
  have hR_last : Γ ⊢[PRAAx]
      coeffMul q F R S X (coeffMul q F R S (coeffPower q F R S X (pred D)) (packedEval q F R S W a (entry B (pred D)))) ≐
      coeffScale q F p (coeffMul q F R S U0 (packedEval q F R S W a (entry B (pred D)))) := by
    refine (coeff_mul_assoc q F R S X (coeffPower q F R S X (pred D)) _ hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S
      ((coeff_mul_comm q F R S X (coeffPower q F R S X (pred D)) pos hF).eqTrans
        ((coeff_power_succ q F R S X (pred D)).eqSymm.eqTrans
          ((coeff_power_congr q F R S (.eqRefl X) (Common.pos_of_one_le hD).eqSymm).eqTrans root)))
      (.eqRefl _)).eqTrans ?_
    exact coeff_scalar_left q F R S p U0 _ pos
  exact hL_split.eqTrans
    ((sum_congr q F hL_term0 hL_tail).eqTrans
      ((add_comm_vec q F _ _).eqTrans
        ((sum_congr q F (.eqRefl _) hR_last.eqSymm).eqTrans
          ((mul_add_vec q F R S X _ _ pos).eqSymm.eqTrans
            (mul_pair_congr q F R S (.eqRefl X) hR_split.eqSymm)))))

/-- Explicit `X`-carry row rule when `X^D = p · ι(uE)`. -/
theorem tower_e_digits_mul_X (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C c : PTm n)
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
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dX := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S X c) k
    Γ ⊢[PRAAx]
      (entry dX zero ≐ coeffScale q a p (coeffMul q a R0 S0 uE (entry d (pred D)))) ⋏
      Fm.all (lt (var 0) (Syn.shift (pred D)) ⟶
        entry (Syn.shift dX) (succ (var 0)) ≐ entry (Syn.shift d) (var 0)) := by
  intro q d dX
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR' hD hFD size hG hX' hY hW' root
  have eX := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffMul q F R S X c)
    hq hF hR' hD hFD size hG hX' hY hW' root
  let sh := towerShiftX q a R0 S0 p D uE d
  have hmul_c : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S X c) ≐
      coeffMul q F R S X (coeffScale q F one c) :=
    (coeff_scalar_right q F R S one X c posq hF1).eqSymm
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dX ≐ towerEEval q F R S W X a D sh :=
    eX.eqTrans ((hmul_c.eqTrans (mul_pair_congr q F R S (.eqRefl X) ed.eqSymm)).eqTrans
      (tower_e_eval_shift_X q F R S R0 S0 W X p a D U0 uE d hq hF1 hR' hD hom huE root).eqSymm)
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dX sh
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hrd := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c k posq
  have hrdX := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S X c) k posq
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  have hrow0 : Γ ⊢[PRAAx] entry dX zero ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry d (pred D))) := by
    have hrX0 := all_scale_at q a D dX zero hrdX h0D
    have hu0 := all_scale_eq_at q a D dX sh zero hu h0D
    exact (hrX0.eqSymm.eqTrans hu0).eqTrans
      ((scalar_right_congr q a one (tower_shift_x_zero q a R0 S0 p D uE d h0D)).eqTrans
        (coeff_scale_one_scale q a p _ posq))
  have hrows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred D)) ⟶
      entry (Syn.shift dX) (succ (var 0)) ≐ entry (Syn.shift d) (var 0)) := by
    ipra_enter [hm] with [hD] using [subst_entry]
    ipra_scope m sh1 Δ1 shifting [p, q, a, R0, S0, D, uE, d, dX, sh]
    have posq' : Δ1 ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
    have hD_pred : Δ1 ⊢[PRAAx] succ (pred D') ≐ D' := (Common.pos_of_one_le hD).eqSymm
    have hsmD : Δ1 ⊢[PRAAx] lt (succ m) D' :=
      lt_congr (.eqRefl (succ m)) hD_pred (Common.succ_le_succ hm)
    have hmD : Δ1 ⊢[PRAAx] lt m D' := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl m)) (le_of_lt hsmD)
    have hrXm := all_scale_at q' a' D' dX' (succ m) (all_scale_shift q a D dX hrdX).wk hsmD
    have hrm := all_scale_at q' a' D' d' m (all_scale_shift q a D d hrd).wk hmD
    have hum := all_scale_eq_at q' a' D' dX' sh' (succ m) (all_scale_eq_shift q a D dX sh hu).wk hsmD
    dsimp only [sh', sh] at hum
    rw [Syn.shift, subst_towerShiftX] at hum
    exact hrXm.eqSymm.eqTrans (hum.eqTrans
      ((scalar_right_congr q' a' one (tower_shift_x_succ q' a' R0' S0' p' D' uE' d' m hsmD)).eqTrans
        ((coeff_scale_one_scale q' a' one (entry d' m) posq').eqTrans hrm)))
  exact .andI hrow0 hrows

private def shiftUpZeroBody : PTm 2 :=
  let b := fstT (var 1)
  select (sg (var 0)) (coeffZero (fstT b) (sndT b)) (entry (sndT (var 1)) (pred (var 0)))

private def towerShiftUpZero (q a D B : PTm n) : PTm n :=
  sequence shiftUpZeroBody D (pairT (pairT q a) B)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerShiftUpZero [subst_sequence]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_up_zero_zero (q a D B : PTm n) (hD : Γ ⊢[PRAAx] lt zero D) :
    Γ ⊢[PRAAx] entry (towerShiftUpZero q a D B) zero ≐ coeffZero q a := by
  refine (sequence_decode shiftUpZeroBody hD).eqTrans ?_
  ipra_eval [shiftUpZeroBody, subst_select, subst_coeffZero]
  exact select_zero _ _ _ sg_zero

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_up_zero_succ (q a D B m : PTm n) (hm : Γ ⊢[PRAAx] lt (succ m) D) :
    Γ ⊢[PRAAx] entry (towerShiftUpZero q a D B) (succ m) ≐ entry B m := by
  refine (sequence_decode shiftUpZeroBody hm).eqTrans ?_
  ipra_eval [shiftUpZeroBody, subst_select, subst_entry]
  refine (select_one _ _ _ (sg_succ m)).eqTrans ?_
  ipra_rw [pred_succ] using [subst_entry]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_up_zero_entry_red (q a D d j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j D)
    (hrd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift d) (var 0)) ≐
        entry (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] coeffScale q a one (entry (towerShiftUpZero q a D d) j) ≐
      entry (towerShiftUpZero q a D d) j := by
  ipra_cases (zero_or_succ j) as [hz, hs] with [hj]
  · have hz0 := (entry_congr (.eqRefl (towerShiftUpZero q a D d)) hz).eqTrans
      (tower_shift_up_zero_zero q a D d (lt_congr hz (.eqRefl D) hj))
    exact (scalar_right_congr q a one hz0).eqTrans
      ((Coefficients.scalar_zero_vec q a one).eqTrans hz0.eqSymm)
  · have hjD := lt_congr hs (.eqRefl D) hj
    have hpredD := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl (pred j))) (le_of_lt hjD)
    have hred_pj : (j ≐ succ (pred j)) :: Γ ⊢[PRAAx]
        coeffScale q a one (entry d (pred j)) ≐ entry d (pred j) :=
      all_scale_at q a D d (pred j) hrd.wk hpredD
    have hsuc := (entry_congr (.eqRefl (towerShiftUpZero q a D d)) hs).eqTrans
      (tower_shift_up_zero_succ q a D d (pred j) hjD)
    exact (scalar_right_congr q a one hsuc).eqTrans (hred_pj.eqTrans hsuc.eqSymm)

/-- Explicit `X`-carry row rule for an **arbitrary** unit `U0 ∈ 𝒜'` with `E`-digits
`u_rows := towerEDigits ... U0`: `X · c` shifts `c`-digits up by 1 and adds
`p · c_{D-1} · u_rows` across all `D` rows. -/
theorem tower_e_digits_mul_X_general (p k F N A D a R S R0 S0 S₂ T U0 Y X W C c : PTm n)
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
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a)) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let uRows := towerEDigits q F R S Y X C N A D a S₂ U0 p U0 k
    let dX := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S X c) k
    let carry := jetScale q a D p (jetAct q a R0 S0 D (entry d (pred D)) uRows)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dX) (var 0) ≐
        entry (Syn.shift (jetAdd q a D (towerShiftUpZero q a D d) carry)) (var 0)) := by
  intro q d uRows dX carry
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR' hD hFD size hG hX' hY hW' root
  have eu := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C U0 hq hF hR' hD hFD size hG hX' hY hW' root
  have eX := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffMul q F R S X c)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  have hD_1 : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  let dRows := towerEImages q F R S W a D d
  let shRows := towerEImages q F R S W a D (towerShiftUpZero q a D d)
  have hsh_ev : Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerShiftUpZero q a D d) ≐
      coeffMul q F R S X (towerEval q F R S X (pred D) dRows) := by
    have hL_split : Γ ⊢[PRAAx] towerEval q F R S X D shRows ≐
        coeffAdd q F (towerEval q F R S X one shRows)
          (coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) shRows)) :=
      (tower_eval_congr q F R S (.eqRefl X) hD_1.eqSymm (.eqRefl shRows)).eqTrans
        (tower_eval_split q F R S X one (pred D) shRows hq hF1 hR')
    have hL_term0 : Γ ⊢[PRAAx] towerEval q F R S X one shRows ≐ coeffZero q F :=
      (tower_eval_succ q F R S X zero shRows).eqTrans
        ((sum_congr q F (tower_eval_zero q F R S X shRows)
          ((mul_pair_congr q F R S (.eqRefl _)
            ((tower_e_images_at q F R S W a D _ zero h0D).eqTrans
              ((monic_eval_congr q F R S W a (tower_shift_up_zero_zero q a D d h0D)).eqTrans
                ((monic_eval_at q F R S W a _).eqSymm.eqTrans
                  (monic_eval_additive q F R S W a posq).andE₁)))).eqTrans
            (empty_product q F R S _))).eqTrans (empty_add_empty q F))
    have htail_eq : Γ ⊢[PRAAx] towerTail q F R S X one (pred D) shRows ≐ towerEval q F R S X (pred D) dRows := by
      dsimp only [shRows, dRows]
      unfold towerEval towerTail
      refine fold_congr _ _ q F (pred D) _ _ ?_
      ipra_enter [hm] with [hD_1] using [subst_crossData, subst_towerEImages, subst_towerShiftUpZero, subst_packedEvalData]
      ipra_scope m sh1 Δ1 shifting [q, F, R, S, W, X, a, D, d]
      let shRows' := towerEImages q' F' R' S' W' a' D' (towerShiftUpZero q' a' D' d')
      let dRows' := towerEImages q' F' R' S' W' a' D' d'
      have hmD : Δ1 ⊢[PRAAx] lt (succ m) D' :=
        le_congr (by ipra_ring : Δ1 ⊢[PRAAx] one + succ m ≐ succ (succ m)) hD_1 (add_le_add_left one hm)
      have hmD0 : Δ1 ⊢[PRAAx] lt m D' := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl m)) (le_of_lt hmD)
      refine (tower_body_at q' F' R' S' X' shRows' one m).eqTrans ?_
      refine (mul_pair_congr q' F' R' S' (.eqRefl _) ?_).eqTrans (tower_summand q' F' R' S' X' dRows' m).eqSymm
      have hidx : Δ1 ⊢[PRAAx] one + m ≐ succ m := by ipra_ring
      exact (entry_congr (.eqRefl shRows') hidx).eqTrans
        ((tower_e_images_at q' F' R' S' W' a' D' (towerShiftUpZero q' a' D' d') (succ m) hmD).eqTrans
          ((monic_eval_congr q' F' R' S' W' a' (tower_shift_up_zero_succ q' a' D' d' m hmD)).eqTrans
            (tower_e_images_at q' F' R' S' W' a' D' d' m hmD0).eqSymm))
    have hX1_act : Γ ⊢[PRAAx]
        coeffMul q F R S (coeffPower q F R S X one) (towerEval q F R S X (pred D) dRows) ≐
        coeffMul q F R S X (towerEval q F R S X (pred D) dRows) := by
      refine (mul_pair_congr q F R S
        ((coeff_power_succ q F R S X zero).eqTrans
          (mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl X))) (.eqRefl _)).eqTrans ?_
      refine (coeff_mul_assoc q F R S (coeffUnit q F R S) X _ hq hF1 hR').eqTrans ?_
      exact (monic_unit_action q F R S (coeffMul q F R S X _) hq hF1 hR').eqTrans
        (one_product q F R S X _ posq)
    refine hL_split.eqTrans ((sum_congr q F hL_term0 ((mul_pair_congr q F R S (.eqRefl _) htail_eq).eqTrans hX1_act)).eqTrans ?_)
    exact zero_add_product q F R S X _ posq
  have hcarry_ev : Γ ⊢[PRAAx] towerEEval q F R S W X a D carry ≐
      coeffMul q F R S X (coeffMul q F R S (coeffPower q F R S X (pred D)) (packedEval q F R S W a (entry d (pred D)))) := by
    refine (tower_e_eval_scale q F R S W X a D p (jetAct q a R0 S0 D (entry d (pred D)) uRows) posq hF1).eqTrans ?_
    refine (scalar_right_congr q F p
      (tower_e_eval_act q F R S R0 S0 W X a D (entry d (pred D)) uRows hq hF1 hR' hom)).eqTrans ?_
    refine (coeff_scalar_right q F R S p (packedEval q F R S W a (entry d (pred D)))
      (towerEEval q F R S W X a D uRows) posq hF1).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl _) ((scalar_right_congr q F p eu).eqTrans
      ((scale_mul q F p one U0 posq).eqTrans
        ((scale_scalar_congr q F U0 (Common.mul_one_right p)).eqTrans root.eqSymm)))).eqTrans ?_
    refine (coeff_mul_comm q F R S _ (coeffPower q F R S X D) posq hF1).eqTrans ?_
    refine (mul_pair_congr q F R S
      ((coeff_power_congr q F R S (.eqRefl X) (Common.pos_of_one_le hD)).eqTrans
        ((coeff_power_succ q F R S X (pred D)).eqTrans (coeff_mul_comm q F R S (coeffPower q F R S X (pred D)) X posq hF1)))
      (.eqRefl _)).eqTrans ?_
    exact coeff_mul_assoc q F R S X (coeffPower q F R S X (pred D)) _ hq hF1 hR'
  have hR_split : Γ ⊢[PRAAx] towerEval q F R S X D dRows ≐
      coeffAdd q F (towerEval q F R S X (pred D) dRows)
        (coeffMul q F R S (coeffPower q F R S X (pred D)) (packedEval q F R S W a (entry d (pred D)))) :=
    (tower_eval_congr q F R S (.eqRefl X) (Common.pos_of_one_le hD) (.eqRefl dRows)).eqTrans
      ((tower_eval_succ q F R S X (pred D) dRows).eqTrans
        (sum_congr q F (.eqRefl _)
          (mul_pair_congr q F R S (.eqRefl _)
            (tower_e_images_at q F R S W a D d (pred D) (Common.pred_lt (Common.pos_of_one_le hD))))))
  have hmul_c : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S X c) ≐
      coeffMul q F R S X (coeffScale q F one c) :=
    (coeff_scalar_right q F R S one X c posq hF1).eqSymm
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dX ≐
      towerEEval q F R S W X a D (jetAdd q a D (towerShiftUpZero q a D d) carry) := by
    refine eX.eqTrans ?_
    refine (hmul_c.eqTrans (mul_pair_congr q F R S (.eqRefl X) ed.eqSymm)).eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl X) hR_split).eqTrans ?_
    refine (mul_add_vec q F R S X _ _ posq).eqTrans ?_
    exact (sum_congr q F hsh_ev.eqSymm hcarry_ev.eqSymm).eqTrans
      (tower_e_eval_add q F R S W X a D (towerShiftUpZero q a D d) carry posq).eqSymm
  have hu := tower_e_unique p k F N A D a R S T U0 X W C dX (jetAdd q a D (towerShiftUpZero q a D d) carry)
    hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hrd := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c k posq
  have hrdX := tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S X c) k posq
  ipra_enter [hj]
  ipra_scope j sh1 Δ1 shifting [p, q, a, R0, S0, D, d, uRows, dX, carry]
  have posq' : Δ1 ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
  have hrdXj := all_scale_at q' a' D' dX' j (all_scale_shift q a D dX hrdX).wk hj
  have huj := all_scale_eq_at q' a' D' dX'
    (sh1 (jetAdd q a D (towerShiftUpZero q a D d) carry)) j
    (all_scale_eq_shift q a D dX (jetAdd q a D (towerShiftUpZero q a D d) carry) hu).wk hj
  dsimp only [sh1] at huj
  rw [Syn.shift, subst_jetAdd, subst_towerShiftUpZero] at huj
  have hsh_red : Δ1 ⊢[PRAAx] coeffScale q' a' one (entry (towerShiftUpZero q' a' D' d') j) ≐
      entry (towerShiftUpZero q' a' D' d') j :=
    tower_shift_up_zero_entry_red q' a' D' d' j hj (all_scale_shift q a D d hrd).wk
  have hcarry_red : Δ1 ⊢[PRAAx] coeffScale q' a' one (entry carry' j) ≐ entry carry' j := by
    dsimp only [carry', carry]
    rw [Syn.shift, subst_jetScale]
    exact (scalar_right_congr q' a' one (jet_scale_at q' a' D' p' _ j hj)).eqTrans
      ((coeff_scale_one_scale q' a' p' _ posq').eqTrans (jet_scale_at q' a' D' p' _ j hj).eqSymm)
  have hrhs_red : Δ1 ⊢[PRAAx]
      coeffScale q' a' one (entry (jetAdd q' a' D' (towerShiftUpZero q' a' D' d') carry') j) ≐
      entry (jetAdd q' a' D' (towerShiftUpZero q' a' D' d') carry') j :=
    (scalar_right_congr q' a' one (jet_add_at q' a' D' _ carry' j hj)).eqTrans
      ((coeff_scale_one_add q' a' _ _ posq' hsh_red hcarry_red).eqTrans
        (jet_add_at q' a' D' _ carry' j hj).eqSymm)
  exact hrdXj.eqSymm.eqTrans (huj.eqTrans hrhs_red)

end TowerRingIsomorphism

#print axioms jet_map_tower_mul
#print axioms tower_e_eval_act
#print axioms tower_e_eval_mul
#print axioms tower_e_digits_add
#print axioms tower_e_digits_scale
#print axioms tower_e_digits_act
#print axioms tower_e_digits_mul
#print axioms tower_e_eval_shift_X
#print axioms tower_e_digits_mul_X
#print axioms tower_e_digits_mul_X_general

end LeanProofs.IPRA.Algebra.FiniteSeries
