import IPRADerivations.Algebra.FiniteSeries.TowerAdicUniqueness

/-! # E-Module Basis Expansion in the Tower Packet `𝒜'`

This module establishes the `E`-linear tower basis calculus in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)`
(`q = p^k`, `F = D · a`, `X = f₀(Y)`) over `E = (ℤ/q)[w]/(f₀)`:
- power-shift difference witness `packedEvalShiftDiff` and `packed_eval_shift_diff`
  relating `packedEval W a r` and `packedEval Y a r` when `W = Y + X · C`,
- `E`-linear tower evaluation `towerEImages` / `towerEEval` and its linearity (`tower_e_eval_zero`,
  `tower_e_eval_add`, `tower_e_eval_scale`, `tower_e_eval_reduced`, `tower_e_prefix_succ`),
- constructive `k`-pass `D`-step `E`-basis expansion `towerEDigits` satisfying
  `towerEEval ... (towerEDigits ... c) ≐ coeffScale q F one c` (`tower_e_expansion`,
  `tower_e_digits_reduced`).

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open MonicCoefficients (monic_unit_action monic_eval_self)

section TowerEBasisExpansion

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Difference witness `Q` with `r(Y + X · C) = r(Y) + X · Q`. -/
def packedEvalShiftDiff (q F R S Y X C a r : PTm n) : PTm n :=
  coeffMul q F R S C (packedFirstQuot q F R S Y (coeffMul q F R S X C) a r)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst packedEvalShiftDiff [subst_coeffMul, subst_packedFirstQuot]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem packed_eval_shift_diff (q F R S Y X C W a r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C)) :
    Γ ⊢[PRAAx] packedEval q F R S W a r ≐
      coeffAdd q F (packedEval q F R S Y a r)
        (coeffMul q F R S X (packedEvalShiftDiff q F R S Y X C a r)) := by
  let h := coeffMul q F R S X C
  refine (packed_eval_point_congr q F R S a r hW).eqTrans ?_
  refine (packed_eval_add_first q F R S Y h a r hq hF hR).eqTrans ?_
  exact sum_congr q F (.eqRefl _) (coeff_mul_assoc q F R S X C _ hq hF hR)

/-- Componentwise evaluation `M ↦ (packedEval W a (M_j))_{j<D}` mapping `E^D` into `(𝒜')^D`. -/
def towerEImages (q F R S W a D M : PTm n) : PTm n :=
  jetMap packedEvalBody D (packedEvalData q F R S W a) M
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerEImages [subst_jetMap, subst_packedEvalData]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem tower_e_images_at (q F R S W a D M j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (towerEImages q F R S W a D M) j ≐ packedEval q F R S W a (entry M j) :=
  (jet_map_at packedEvalBody D (packedEvalData q F R S W a) M j hj).eqTrans
    (monic_eval_at q F R S W a (entry M j))

/-- Evaluate an `E`-coefficient polynomial `∑_{j<D} ι(M_j) · X^j` in `𝒜'`. -/
def towerEEval (q F R S W X a D M : PTm n) : PTm n :=
  towerEval q F R S X D (towerEImages q F R S W a D M)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerEEval [subst_towerEval, subst_towerEImages]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem tower_e_eval_congr (q F R S : PTm n) {W W' X X' a D D' M M' : PTm n}
    (hW : Γ ⊢[PRAAx] W ≐ W') (hX : Γ ⊢[PRAAx] X ≐ X') (hD : Γ ⊢[PRAAx] D ≐ D')
    (hM : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D M ≐ towerEEval q F R S W' X' a D' M' := by
  ipra_congr (towerEEval (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, hW, hX, .eqRefl a, hD, hM]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem tower_e_eval_reduced (q F R S W X a D M : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (towerEEval q F R S W X a D M) ≐ towerEEval q F R S W X a D M := by
  unfold towerEEval towerEval towerTail
  refine fold_scale towerBody towerBody q F one D _ _ hq ?_
  ipra_enter [_hj] with [hq] using [subst_crossData]
  exact (scalar_right_congr _ _ _ (tower_summand _ _ _ _ _ _ _)).eqTrans
    ((one_product _ _ _ _ _ _ hq).eqTrans (tower_summand _ _ _ _ _ _ _).eqSymm)

omit [MonicCoefficients] in
theorem tower_e_eval_zero (q F R S W X a D : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (jetZero q a D) ≐ coeffZero q F := by
  refine tower_eval_vanish q F R S X D _ hq hF ?_
  ipra_enter [hj] with [hq] using [subst_towerEImages, subst_entry, subst_coeffScale, subst_coeffZero]
  ipra_scope j sh Δ shifting [q, F, R, S, W, a, D]
  refine (scalar_right_congr q' F' one (tower_e_images_at q' F' R' S' W' a' D' (jetZero q' a' D') j hj)).eqTrans ?_
  refine (scalar_right_congr q' F' one
    (monic_eval_congr q' F' R' S' W' a' (jet_zero_at q' a' D' j hj))).eqTrans ?_
  refine (scalar_right_congr q' F' one ((monic_eval_at q' F' R' S' W' a' (coeffZero q' a')).eqSymm.eqTrans
    (monic_eval_additive q' F' R' S' W' a' hq).andE₁)).eqTrans ?_
  exact Coefficients.scalar_zero_vec q' F' one

omit [MonicCoefficients] in
private theorem tower_e_images_add (q F R S W a D M₁ M₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] towerEImages q F R S W a D (jetAdd q a D M₁ M₂) ≐
      jetAdd q F D (towerEImages q F R S W a D M₁) (towerEImages q F R S W a D M₂) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hq] using [subst_towerEImages, subst_jetAdd, subst_entry]
  ipra_scope j sh Δ shifting [q, F, R, S, W, a, D, M₁, M₂]
  refine (tower_e_images_at q' F' R' S' W' a' D' (jetAdd q' a' D' M₁' M₂') j hj).eqTrans ?_
  refine (monic_eval_congr q' F' R' S' W' a' (jet_add_at q' a' D' M₁' M₂' j hj)).eqTrans ?_
  refine (packed_eval_coeff_add q' F' R' S' W' a' (entry M₁' j) (entry M₂' j) hq).eqTrans ?_
  refine (sum_congr q' F'
    (tower_e_images_at q' F' R' S' W' a' D' M₁' j hj).eqSymm
    (tower_e_images_at q' F' R' S' W' a' D' M₂' j hj).eqSymm).eqTrans ?_
  exact (jet_add_at q' F' D' (towerEImages q' F' R' S' W' a' D' M₁')
    (towerEImages q' F' R' S' W' a' D' M₂') j hj).eqSymm

omit [MonicCoefficients] in
theorem tower_e_eval_add (q F R S W X a D M₁ M₂ : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (jetAdd q a D M₁ M₂) ≐
      coeffAdd q F (towerEEval q F R S W X a D M₁) (towerEEval q F R S W X a D M₂) :=
  (tower_eval_congr q F R S (.eqRefl X) (.eqRefl D)
    (tower_e_images_add q F R S W a D M₁ M₂ hq)).eqTrans
    (tower_eval_add q F R S X D _ _ hq)

omit [MonicCoefficients] in
private theorem tower_e_images_scale (q F R S W a D s M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] towerEImages q F R S W a D (jetScale q a D s M) ≐
      jetScale q F D s (towerEImages q F R S W a D M) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hq] using [subst_towerEImages, subst_jetScale, subst_entry]
  ipra_scope j sh Δ shifting [q, F, R, S, W, a, D, s, M]
  refine (tower_e_images_at q' F' R' S' W' a' D' (jetScale q' a' D' s' M') j hj).eqTrans ?_
  refine (monic_eval_congr q' F' R' S' W' a' (jet_scale_at q' a' D' s' M' j hj)).eqTrans ?_
  refine (monic_eval_scale q' F' R' S' W' a' s' (entry M' j) hq).eqTrans ?_
  exact (scalar_right_congr q' F' s'
    (tower_e_images_at q' F' R' S' W' a' D' M' j hj).eqSymm).eqTrans
    (jet_scale_at q' F' D' s' (towerEImages q' F' R' S' W' a' D' M') j hj).eqSymm

omit [MonicCoefficients] in
theorem tower_e_eval_scale (q F R S W X a D s M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (jetScale q a D s M) ≐
      coeffScale q F s (towerEEval q F R S W X a D M) :=
  (tower_eval_congr q F R S (.eqRefl X) (.eqRefl D)
    (tower_e_images_scale q F R S W a D s M hq)).eqTrans
    (tower_eval_scale q F R S X D s _ hq hF)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem tower_e_prefix_succ (q F R S W X a D m M : PTm n) (hm : Γ ⊢[PRAAx] lt m D) :
    Γ ⊢[PRAAx] towerEval q F R S X (succ m) (towerEImages q F R S W a D M) ≐
      coeffAdd q F (towerEval q F R S X m (towerEImages q F R S W a D M))
        (coeffMul q F R S (coeffPower q F R S X m) (packedEval q F R S W a (entry M m))) :=
  (tower_eval_succ q F R S X m (towerEImages q F R S W a D M)).eqTrans
    (sum_congr q F (.eqRefl _)
      (mul_pair_congr q F R S (.eqRefl _) (tower_e_images_at q F R S W a D M m hm)))

private def towerStepRem (q N A D a S₂ z : PTm n) : PTm n :=
  scalarRemainder q S₂ N A a z (pred D * a)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerStepRem [subst_scalarRemainder]

private def towerStepDigit (q N A D a S₂ z : PTm n) : PTm n :=
  coeffScale q a one (towerStepRem q N A D a S₂ z)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerStepDigit [subst_coeffScale, subst_towerStepRem]

private def towerStepNext (q F R S Y X C N A D a S₂ z : PTm n) : PTm n :=
  coeffSub q F
    (packedEval q F R S Y (pred D * a) (scalarQuotient q S₂ N A a z (pred D * a)))
    (packedEvalShiftDiff q F R S Y X C a (towerStepRem q N A D a S₂ z))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerStepNext [subst_coeffSub, subst_packedEval, subst_scalarQuotient,
  subst_packedEvalShiftDiff, subst_towerStepRem]

private theorem tower_step_identity (q F R S Y X C W N A D a S₂ z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis q F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C)) :
    Γ ⊢[PRAAx] coeffScale q F one z ≐
      coeffAdd q F (packedEval q F R S W a (towerStepDigit q N A D a S₂ z))
        (coeffMul q F R S X (towerStepNext q F R S Y X C N A D a S₂ z)) := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hD1E : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  have hFG : Γ ⊢[PRAAx] a + pred D * a ≐ F :=
    (by ipra_ring : Γ ⊢[PRAAx] a + pred D * a ≐ (one + pred D) * a).eqTrans
      ((congrMul hD1E (.eqRefl a)).eqTrans hFD)
  have sizeGm : Γ ⊢[PRAAx] le (succ (a + pred D * a)) N :=
    le_of_lt (lt_congr (congrSucc hFG.eqSymm) (.eqRefl N) size)
  let t := scalarQuotient q S₂ N A a z (pred D * a)
  let r := towerStepRem q N A D a S₂ z
  let tY := packedEval q F R S Y (pred D * a) t
  let rY := packedEval q F R S Y a r
  let rW := packedEval q F R S W a (towerStepDigit q N A D a S₂ z)
  let Q := packedEvalShiftDiff q F R S Y X C a r
  have hdiv : Γ ⊢[PRAAx] packedEval q F R S Y (a + pred D * a) z ≐
      coeffAdd q F (coeffMul q F R S tY (packedEval q F R S Y (succ a) A)) rY :=
    scalar_division q S₂ F R S Y N A a z (pred D * a) hq hF1 hR hG sizeGm
  have hself : Γ ⊢[PRAAx] packedEval q F R S Y (a + pred D * a) z ≐ coeffScale q F one z :=
    (packed_eval_length_congr q F R S Y z hFG).eqTrans
      ((packed_eval_point_congr q F R S F z hY).eqTrans (monic_eval_self q F R S z hq hF hR))
  have h_mul_tX : Γ ⊢[PRAAx] coeffMul q F R S tY (packedEval q F R S Y (succ a) A) ≐
      coeffMul q F R S X tY :=
    (mul_pair_congr q F R S (.eqRefl tY) hX.eqSymm).eqTrans (coeff_mul_comm q F R S tY X pos hF1)
  have h_rW_eq : Γ ⊢[PRAAx] rW ≐ packedEval q F R S W a r :=
    (monic_eval_scale q F R S W a one r pos).eqTrans (monic_eval_reduced q F R S W a r pos)
  have hshift := packed_eval_shift_diff q F R S Y X C W a r hq hF1 hR hW
  have hrY_red : Γ ⊢[PRAAx] coeffScale q F one rY ≐ rY := monic_eval_reduced q F R S Y a r pos
  have hXQ_red : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S X Q) ≐ coeffMul q F R S X Q :=
    one_product q F R S X Q pos
  have h_rY_sub : Γ ⊢[PRAAx] rY ≐ coeffSub q F rW (coeffMul q F R S X Q) :=
    coeff_sub_of_add q F rY (coeffMul q F R S X Q) rW pos hrY_red hXQ_red
      (hshift.eqSymm.eqTrans h_rW_eq.eqSymm)
  have h_tX_XQ : Γ ⊢[PRAAx]
      coeffAdd q F (coeffMul q F R S X tY) (coeffSub q F rW (coeffMul q F R S X Q)) ≐
      coeffAdd q F rW (coeffMul q F R S X (coeffSub q F tY Q)) := by
    refine (add_comm_vec q F _ _).eqTrans ?_
    refine (add_assoc_vec q F rW (coeffNeg q F (coeffMul q F R S X Q)) (coeffMul q F R S X tY) pos).eqTrans ?_
    refine sum_congr q F (.eqRefl rW) ?_
    refine (add_comm_vec q F _ _).eqTrans ?_
    exact (coeff_mul_sub_right q F R S X tY Q pos hF1).eqSymm
  exact hself.eqSymm.eqTrans (hdiv.eqTrans
    ((sum_congr q F h_mul_tX h_rY_sub).eqTrans h_tX_XQ))

private def towerPassCtx (q F R S Y X C N A D a S₂ : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT Y X) C))
    (pairT (pairT (pairT N A) (pairT D a)) S₂)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerPassCtx

private def towerPassBaseBody : PTm 1 :=
  let ctx := fstT (var 0)
  let b := fstT ctx
  let qF := fstT (fstT b)
  coeffScale (fstT qF) (sndT qF) one (sndT (var 0))

private def towerPassStepBody : PTm 3 :=
  let ctx := fstT (var 2)
  let b := fstT ctx
  let qF := fstT (fstT b)
  let rs := sndT (fstT b)
  let yxc := sndT b
  let yx := fstT yxc
  let s := sndT ctx
  let na := fstT (fstT s)
  let da := sndT (fstT s)
  towerStepNext (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT yx) (sndT yx) (sndT yxc)
    (fstT na) (sndT na) (fstT da) (sndT da) (sndT s) (var 1)

private def towerPassState (q F R S Y X C N A D a S₂ z j : PTm n) : PTm n :=
  ap2 (rec2 towerPassBaseBody towerPassStepBody) j
    (pairT (towerPassCtx q F R S Y X C N A D a S₂) z)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerPassState [subst_ap2, subst_towerPassCtx]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_pass_state_zero (q F R S Y X C N A D a S₂ z : PTm n) :
    Γ ⊢[PRAAx] towerPassState q F R S Y X C N A D a S₂ z zero ≐ coeffScale q F one z := by
  refine (rec2_zero towerPassBaseBody towerPassStepBody _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 towerPassBaseBody (pairT (towerPassCtx q F R S Y X C N A D a S₂) z) ≐ _
  ipra_eval [inst1, towerPassBaseBody, towerPassCtx, subst_coeffScale]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_pass_state_succ (q F R S Y X C N A D a S₂ z j : PTm n) :
    Γ ⊢[PRAAx] towerPassState q F R S Y X C N A D a S₂ z (succ j) ≐
      towerStepNext q F R S Y X C N A D a S₂ (towerPassState q F R S Y X C N A D a S₂ z j) := by
  refine (rec2_succ towerPassBaseBody towerPassStepBody j _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 towerPassStepBody j
    (towerPassState q F R S Y X C N A D a S₂ z j)
    (pairT (towerPassCtx q F R S Y X C N A D a S₂) z) ≐ _
  ipra_eval [towerPassStepBody, towerPassCtx, subst_towerStepNext]

private def towerPassDigitBody : PTm 2 :=
  let ctx := fstT (var 1)
  let q := fstT (fstT (fstT (fstT ctx)))
  let s := sndT ctx
  let na := fstT (fstT s)
  let da := sndT (fstT s)
  towerStepDigit q (fstT na) (sndT na) (fstT da) (sndT da) (sndT s)
    (ap2 (rec2 towerPassBaseBody towerPassStepBody) (var 0) (var 1))

private def towerPassDigits (q F R S Y X C N A D a S₂ z : PTm n) : PTm n :=
  sequence towerPassDigitBody D (pairT (towerPassCtx q F R S Y X C N A D a S₂) z)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerPassDigits [subst_sequence, subst_towerPassCtx]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_pass_digits_at (q F R S Y X C N A D a S₂ z j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (towerPassDigits q F R S Y X C N A D a S₂ z) j ≐
      towerStepDigit q N A D a S₂ (towerPassState q F R S Y X C N A D a S₂ z j) := by
  refine (sequence_decode towerPassDigitBody hj).eqTrans ?_
  unfold towerPassState
  ipra_eval [towerPassDigitBody, towerPassCtx, subst_towerStepDigit, subst_ap2]

private def towerPassRem (q F R S Y X C N A D a S₂ U0 z : PTm n) : PTm n :=
  coeffMul q F R S U0 (towerPassState q F R S Y X C N A D a S₂ z D)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerPassRem [subst_coeffMul, subst_towerPassState]

private theorem tower_pass_prefix (q F R S Y X C W N A D a S₂ z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis q F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C))
    (hm : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] coeffScale q F one z ≐
      coeffAdd q F
        (towerEval q F R S X m
          (towerEImages q F R S W a D (towerPassDigits q F R S Y X C N A D a S₂ z)))
        (coeffMul q F R S (coeffPower q F R S X m) (towerPassState q F R S Y X C N A D a S₂ z m)) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have himp (t : PTm n) : Γ ⊢[PRAAx] le t D ⟶
      coeffScale q F one z ≐
        coeffAdd q F
          (towerEval q F R S X t
            (towerEImages q F R S W a D (towerPassDigits q F R S Y X C N A D a S₂ z)))
          (coeffMul q F R S (coeffPower q F R S X t) (towerPassState q F R S Y X C N A D a S₂ z t)) := by
    ipra_induct t using [subst_towerEval, subst_towerEImages, subst_towerPassDigits, subst_coeffMul,
      subst_coeffPower, subst_towerPassState, subst_coeffAdd, subst_coeffScale]
    · ipra_enter [_hm] with [hq, hF1, hR, pos]
        using [subst_towerEval, subst_towerEImages, subst_towerPassDigits, subst_coeffMul,
          subst_coeffPower, subst_towerPassState, subst_coeffAdd, subst_coeffScale]
      have hst0 := (mul_pair_congr q F R S (coeff_power_zero q F R S X)
        (tower_pass_state_zero q F R S Y X C N A D a S₂ z)).eqTrans
        (monic_unit_action q F R S (coeffScale q F one z) hq hF1 hR)
      exact (zero_scalar q F one z pos).eqSymm.eqTrans
        (sum_congr q F
          (tower_eval_zero q F R S X
            (towerEImages q F R S W a D (towerPassDigits q F R S Y X C N A D a S₂ z))).eqSymm
          (hst0.eqTrans (coeff_scale_one_scale q F one z pos)).eqSymm)
    · ipra_step [ih] with [hq, hF, hF1, hR, hD, hFD, size, hG, hX, hY, hW, pos]
        using [subst_towerEval, subst_towerEImages, subst_towerPassDigits, subst_coeffMul,
          subst_coeffPower, subst_towerPassState, subst_coeffAdd, subst_coeffScale]
      ipra_enter [hm'] with [ih, hq, hF, hF1, hR, hD, hFD, size, hG, hX, hY, hW, pos]
        using [subst_towerEval, subst_towerEImages, subst_towerPassDigits, subst_coeffMul,
          subst_coeffPower, subst_towerPassState, subst_coeffAdd, subst_coeffScale]
      ipra_scope m' sh Δ shifting [q, F, R, S, Y, X, C, W, N, A, D, a, S₂, z]
      have prev := ih.impE (le_trans (le_succ_self m') hm')
      let st := towerPassState q' F' R' S' Y' X' C' N' A' D' a' S₂' z' m'
      let dig := towerStepDigit q' N' A' D' a' S₂' st
      let st1 := towerStepNext q' F' R' S' Y' X' C' N' A' D' a' S₂' st
      have step := tower_step_identity (Γ := Δ) q' F' R' S' Y' X' C' W' N' A' D' a' S₂' st
        hq hF hR hD hFD size hG hX hY hW
      have hst_red : Δ ⊢[PRAAx] coeffMul q' F' R' S' (coeffPower q' F' R' S' X' m') st ≐
          coeffMul q' F' R' S' (coeffPower q' F' R' S' X' m') (coeffScale q' F' one st) :=
        (one_product q' F' R' S' _ st pos).eqSymm.eqTrans
          (coeff_scalar_right q' F' R' S' one _ st pos hF1).eqSymm
      have hrw1 : Δ ⊢[PRAAx]
          coeffMul q' F' R' S' (coeffPower q' F' R' S' X' m') st ≐
          coeffAdd q' F'
            (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' m') (packedEval q' F' R' S' W' a' dig))
            (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' (succ m')) st1) := by
        refine hst_red.eqTrans ((mul_pair_congr q' F' R' S' (.eqRefl _) step).eqTrans ?_)
        refine (mul_add_vec q' F' R' S' _ _ _ pos).eqTrans ?_
        refine sum_congr q' F' (.eqRefl _) ?_
        refine (coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' X' m') X' st1 hq hF1 hR).eqSymm.eqTrans ?_
        exact mul_pair_congr q' F' R' S' (coeff_power_succ q' F' R' S' X' m').eqSymm (.eqRefl st1)
      have hdig_at : Δ ⊢[PRAAx]
          entry (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂' z') m' ≐ dig :=
        tower_pass_digits_at q' F' R' S' Y' X' C' N' A' D' a' S₂' z' m' hm'
      have hsuc := tower_e_prefix_succ (Γ := Δ) q' F' R' S' W' X' a' D' m'
        (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂' z') hm'
      have hst1 := tower_pass_state_succ (Γ := Δ) q' F' R' S' Y' X' C' N' A' D' a' S₂' z' m'
      refine prev.eqTrans ?_
      refine (sum_congr q' F' (.eqRefl _) hrw1).eqTrans ?_
      refine (add_assoc_vec q' F' _ _ _ pos).eqSymm.eqTrans ?_
      refine sum_congr q' F' ?_ (mul_pair_congr q' F' R' S' (.eqRefl _) hst1.eqSymm)
      exact (sum_congr q' F' (.eqRefl _) (mul_pair_congr q' F' R' S' (.eqRefl _)
        (monic_eval_congr q' F' R' S' W' a' hdig_at.eqSymm))).eqTrans hsuc.eqSymm
  exact (himp m).impE hm

private theorem tower_pass_identity (q F R S Y X C W N A D a S₂ U0 p z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis q F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0) :
    Γ ⊢[PRAAx] coeffScale q F one z ≐
      coeffAdd q F
        (towerEEval q F R S W X a D (towerPassDigits q F R S Y X C N A D a S₂ z))
        (coeffScale q F p (towerPassRem q F R S Y X C N A D a S₂ U0 z)) := by
  have pos := le_trans Common.one_le_two hq
  refine (tower_pass_prefix q F R S Y X C W N A D a S₂ z D
    hq hF hR hD hFD size hG hX hY hW (le_refl D)).eqTrans ?_
  refine sum_congr q F (.eqRefl _) ?_
  refine (mul_pair_congr q F R S root (.eqRefl _)).eqTrans ?_
  exact coeff_scalar_left q F R S p U0 _ pos

private def towerOuterBaseBody : PTm 1 :=
  let ctx := fstT (fstT (var 0))
  let b := fstT ctx
  let qF := fstT (fstT b)
  coeffScale (fstT qF) (sndT qF) one (sndT (sndT (var 0)))

private def towerOuterRemStepBody : PTm 3 :=
  let ctxU0 := fstT (var 2)
  let ctx := fstT ctxU0
  let b := fstT ctx
  let qF := fstT (fstT b)
  let rs := sndT (fstT b)
  let D := fstT (sndT (fstT (sndT ctx)))
  coeffMul (fstT qF) (sndT qF) (fstT rs) (sndT rs) (sndT ctxU0)
    (ap2 (rec2 towerPassBaseBody towerPassStepBody) D (pairT ctx (var 1)))

private def towerOuterRem (q F R S Y X C N A D a S₂ U0 p c t : PTm n) : PTm n :=
  ap2 (rec2 towerOuterBaseBody towerOuterRemStepBody) t
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerOuterRem [subst_ap2, subst_towerPassCtx]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_outer_rem_zero (q F R S Y X C N A D a S₂ U0 p c : PTm n) :
    Γ ⊢[PRAAx] towerOuterRem q F R S Y X C N A D a S₂ U0 p c zero ≐ coeffScale q F one c := by
  refine (rec2_zero towerOuterBaseBody towerOuterRemStepBody _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 towerOuterBaseBody
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c)) ≐ _
  ipra_eval [inst1, towerOuterBaseBody, towerPassCtx, subst_coeffScale]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_outer_rem_succ (q F R S Y X C N A D a S₂ U0 p c t : PTm n) :
    Γ ⊢[PRAAx] towerOuterRem q F R S Y X C N A D a S₂ U0 p c (succ t) ≐
      towerPassRem q F R S Y X C N A D a S₂ U0 (towerOuterRem q F R S Y X C N A D a S₂ U0 p c t) := by
  refine (rec2_succ towerOuterBaseBody towerOuterRemStepBody t _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 towerOuterRemStepBody t
    (towerOuterRem q F R S Y X C N A D a S₂ U0 p c t)
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c)) ≐ _
  unfold towerPassRem towerPassState
  ipra_eval [towerOuterRemStepBody, towerPassCtx, subst_coeffMul, subst_ap2]

private def towerOuterAccBaseBody : PTm 1 :=
  let ctx := fstT (fstT (var 0))
  let b := fstT ctx
  let qF := fstT (fstT b)
  let da := sndT (fstT (sndT ctx))
  jetZero (fstT qF) (sndT da) (fstT da)

private def towerOuterAccStepBody : PTm 3 :=
  let ctx := fstT (fstT (var 2))
  let q := fstT (fstT (fstT (fstT ctx)))
  let da := sndT (fstT (sndT ctx))
  let D := fstT da
  let a := sndT da
  let p := fstT (sndT (var 2))
  let rem_t := ap2 (rec2 towerOuterBaseBody towerOuterRemStepBody) (var 0) (var 2)
  jetAdd q a D (var 1)
    (jetScale q a D (pw p (var 0))
      (sequence towerPassDigitBody D (pairT ctx rem_t)))

private def towerOuterAcc (q F R S Y X C N A D a S₂ U0 p c t : PTm n) : PTm n :=
  ap2 (rec2 towerOuterAccBaseBody towerOuterAccStepBody) t
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerOuterAcc [subst_ap2, subst_towerPassCtx]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_outer_acc_zero (q F R S Y X C N A D a S₂ U0 p c : PTm n) :
    Γ ⊢[PRAAx] towerOuterAcc q F R S Y X C N A D a S₂ U0 p c zero ≐ jetZero q a D := by
  refine (rec2_zero towerOuterAccBaseBody towerOuterAccStepBody _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 towerOuterAccBaseBody
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c)) ≐ _
  ipra_eval [inst1, towerOuterAccBaseBody, towerPassCtx, subst_jetZero]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_outer_acc_succ (q F R S Y X C N A D a S₂ U0 p c t : PTm n) :
    Γ ⊢[PRAAx] towerOuterAcc q F R S Y X C N A D a S₂ U0 p c (succ t) ≐
      jetAdd q a D (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c t)
        (jetScale q a D (pw p t)
          (towerPassDigits q F R S Y X C N A D a S₂
            (towerOuterRem q F R S Y X C N A D a S₂ U0 p c t))) := by
  refine (rec2_succ towerOuterAccBaseBody towerOuterAccStepBody t _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 towerOuterAccStepBody t
    (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c t)
    (pairT (pairT (towerPassCtx q F R S Y X C N A D a S₂) U0) (pairT p c)) ≐ _
  unfold towerPassDigits towerOuterRem
  ipra_eval [towerOuterAccStepBody, towerPassCtx, subst_jetAdd, subst_jetScale, subst_sequence,
    subst_ap2, pw]

/-- Constructive `E`-basis coordinate extractor `c ↦ (M_0, ..., M_{D-1}) ∈ E^D` with
`∑_{j<D} ι(M_j) · X^j = coeffScale q F one c` in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)`. -/
def towerEDigits (q F R S Y X C N A D a S₂ U0 p c k : PTm n) : PTm n :=
  towerOuterAcc q F R S Y X C N A D a S₂ U0 p c k
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst towerEDigits [subst_towerOuterAcc]

private theorem tower_e_expansion_inv (q p F R S N A D a S₂ U0 Y X W C c t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis q F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0) :
    Γ ⊢[PRAAx] coeffScale q F one c ≐
      coeffAdd q F
        (towerEEval q F R S W X a D (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c t))
        (coeffScale q F (pw p t) (towerOuterRem q F R S Y X C N A D a S₂ U0 p c t)) := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  ipra_induct t using [subst_towerEEval, subst_towerOuterAcc, subst_towerOuterRem,
    subst_coeffAdd, subst_coeffScale, pw]
  · ipra_rw [pw_zero] using [subst_coeffScale]
    have hz := tower_e_eval_zero q F R S W X a D pos hF1
    have hacc : Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c zero) ≐
        towerEEval q F R S W X a D (jetZero q a D) :=
      tower_e_eval_congr q F R S (.eqRefl W) (.eqRefl X) (.eqRefl D)
        (tower_outer_acc_zero q F R S Y X C N A D a S₂ U0 p c)
    have hrem : Γ ⊢[PRAAx] coeffScale q F one (towerOuterRem q F R S Y X C N A D a S₂ U0 p c zero) ≐
        coeffScale q F one (coeffScale q F one c) :=
      scalar_right_congr q F one (tower_outer_rem_zero q F R S Y X C N A D a S₂ U0 p c)
    exact (zero_scalar q F one c pos).eqSymm.eqTrans
      (sum_congr q F (hacc.eqTrans hz).eqSymm (hrem.eqTrans (coeff_scale_one_scale q F one c pos)).eqSymm)
  · ipra_step [ih] with [hq, hF, hF1, hR, hD, hFD, size, hG, hX, hY, hW, root, pos]
      using [subst_towerEEval, subst_towerOuterAcc, subst_towerOuterRem, subst_coeffAdd,
        subst_coeffScale, pw]
    ipra_scope t' sh Δ shifting [q, F, R, S, Y, X, C, W, N, A, D, a, S₂, U0, p, c]
    let rem_t := towerOuterRem q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t'
    have hpass := tower_pass_identity (Γ := Δ) q' F' R' S' Y' X' C' W' N' A' D' a' S₂' U0' p' rem_t
      hq hF hR hD hFD size hG hX hY hW root
    have hscale_pass : Δ ⊢[PRAAx] coeffScale q' F' (pw p' t') rem_t ≐
        coeffAdd q' F'
          (coeffScale q' F' (pw p' t')
            (towerEEval q' F' R' S' W' X' a' D' (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂' rem_t)))
          (coeffScale q' F' (pw p' (succ t'))
            (towerPassRem q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' rem_t)) := by
      have hs1 : Δ ⊢[PRAAx] coeffScale q' F' (pw p' t') rem_t ≐
          coeffScale q' F' (pw p' t') (coeffScale q' F' one rem_t) :=
        ((scale_mul q' F' (pw p' t') one rem_t pos).eqTrans
          (scale_scalar_congr q' F' rem_t ((mul_comm (pw p' t') one).eqTrans (one_mul (pw p' t'))))).eqSymm
      refine hs1.eqTrans ((scalar_right_congr q' F' (pw p' t') hpass).eqTrans ?_)
      refine (scalar_sum_vec q' F' (pw p' t') _ _ pos).eqTrans (sum_congr q' F' (.eqRefl _) ?_)
      refine (scale_mul q' F' (pw p' t') p' _ pos).eqTrans ?_
      ipra_rw [(pw_succ p' t').eqSymm] using [subst_coeffScale]
    have hev_succ := tower_e_eval_congr (Γ := Δ) (a := a') q' F' R' S' (.eqRefl W') (.eqRefl X') (.eqRefl D')
      (tower_outer_acc_succ q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t')
    have hev_add := tower_e_eval_add (Γ := Δ) q' F' R' S' W' X' a' D'
      (towerOuterAcc q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t')
      (jetScale q' a' D' (pw p' t') (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂' rem_t)) pos
    have hev_sc := tower_e_eval_scale (Γ := Δ) q' F' R' S' W' X' a' D' (pw p' t')
      (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂' rem_t) pos hF1
    have hrem_succ := tower_outer_rem_succ (Γ := Δ) q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t'
    refine ih.eqTrans ((sum_congr q' F' (.eqRefl _) hscale_pass).eqTrans ?_)
    refine (add_assoc_vec q' F' _ _ _ pos).eqSymm.eqTrans ?_
    exact sum_congr q' F'
      ((sum_congr q' F' (.eqRefl _) hev_sc.eqSymm).eqTrans (hev_add.eqSymm.eqTrans hev_succ.eqSymm))
      (scalar_right_congr q' F' (pw p' (succ t')) hrem_succ.eqSymm)

/-- Constructive `E`-basis expansion: every element `c` of `𝒜'` expands as
`towerEEval q F R S W X a D (towerEDigits ... c)`. -/
theorem tower_e_expansion (p k F R S N A D a S₂ U0 Y X W C c : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le two F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F Y (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0) :
    let q := pw p k
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerEDigits q F R S Y X C N A D a S₂ U0 p c k) ≐
      coeffScale q F one c := by
  intro q
  have pos := le_trans Common.one_le_two hq
  have hinv := tower_e_expansion_inv q p F R S N A D a S₂ U0 Y X W C c k
    hq hF hR hD hFD size hG hX hY hW root
  have hk0 := hinv.eqTrans
    (sum_congr q F (.eqRefl _)
      (ModularCoefficients.coeff_scale_dvd q F q (towerOuterRem q F R S Y X C N A D a S₂ U0 p c k)
        pos (dvd_self' (Common.pos_of_one_le pos))))
  have hev_red := tower_e_eval_reduced q F R S W X a D
    (towerEDigits q F R S Y X C N A D a S₂ U0 p c k) pos
  exact (coeff_add_zero_of_red q F _ pos hev_red).eqSymm.eqTrans hk0.eqSymm

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem tower_outer_acc_entry_reduced (q F R S Y X C N A D a S₂ U0 p c t j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coeffScale q a one (entry (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c t) j) ≐
      entry (towerOuterAcc q F R S Y X C N A D a S₂ U0 p c t) j := by
  ipra_induct t using [subst_coeffScale, subst_entry, subst_towerOuterAcc]
  · have hz := (entry_congr (tower_outer_acc_zero q F R S Y X C N A D a S₂ U0 p c) (.eqRefl j)).eqTrans
      (jet_zero_at q a D j hj)
    exact (scalar_right_congr q a one hz).eqTrans
      ((Coefficients.scalar_zero_vec q a one).eqTrans hz.eqSymm)
  · ipra_step [ih] with [hq, hj] using [subst_coeffScale, subst_entry, subst_towerOuterAcc]
    ipra_scope t' sh Δ shifting [q, F, R, S, Y, X, C, N, A, D, a, S₂, U0, p, c, j]
    let acc := towerOuterAcc q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t'
    let step := jetScale q' a' D' (pw p' t')
      (towerPassDigits q' F' R' S' Y' X' C' N' A' D' a' S₂'
        (towerOuterRem q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t'))
    have hsucc := entry_congr (Γ := Δ) (tower_outer_acc_succ q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' t') (.eqRefl j')
    have hj_add := hsucc.eqTrans (jet_add_at q' a' D' acc step j' hj)
    have hred_step : Δ ⊢[PRAAx] coeffScale q' a' one (entry step j') ≐ entry step j' :=
      (scalar_right_congr q' a' one (jet_scale_at q' a' D' _ _ j' hj)).eqTrans
        ((coeff_scale_one_scale q' a' _ _ hq).eqTrans (jet_scale_at q' a' D' _ _ j' hj).eqSymm)
    exact (scalar_right_congr q' a' one hj_add).eqTrans
      ((coeff_scale_one_add q' a' (entry acc j') (entry step j') hq ih hred_step).eqTrans
        hj_add.eqSymm)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Every row `j < D` of `towerEDigits ... c` is `1`-reduced modulo `q` of width `a`. -/
theorem tower_e_digits_reduced (q F R S Y X C N A D a S₂ U0 p c k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one
        (entry (Syn.shift (towerEDigits q F R S Y X C N A D a S₂ U0 p c k)) (var 0)) ≐
        entry (Syn.shift (towerEDigits q F R S Y X C N A D a S₂ U0 p c k)) (var 0)) := by
  ipra_enter [hj] with [hq] using [subst_coeffScale, subst_entry, subst_towerEDigits]
  ipra_scope j sh Δ shifting [q, F, R, S, Y, X, C, N, A, D, a, S₂, U0, p, c, k]
  exact tower_outer_acc_entry_reduced q' F' R' S' Y' X' C' N' A' D' a' S₂' U0' p' c' k' j hq hj

end TowerEBasisExpansion

#print axioms packed_eval_shift_diff
#print axioms tower_e_images_at
#print axioms tower_e_eval_congr
#print axioms tower_e_eval_reduced
#print axioms tower_e_eval_zero
#print axioms tower_e_eval_add
#print axioms tower_e_eval_scale
#print axioms tower_e_prefix_succ
#print axioms tower_e_expansion
#print axioms tower_e_digits_reduced

end LeanProofs.IPRA.Algebra.FiniteSeries
