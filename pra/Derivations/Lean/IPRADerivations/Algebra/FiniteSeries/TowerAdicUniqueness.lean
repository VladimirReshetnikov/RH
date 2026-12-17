import IPRADerivations.Algebra.FiniteSeries.ScalarAdicExpansion
import IPRADerivations.Algebra.FiniteSeries.TowerResidueSquare
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

/-! # Y-adic Digit Uniqueness and General-Unit Tower Roots and Inclusions

This module establishes:
- shared modular scalar-vector helpers (`dvd_of_scale_one_zero`, `scale_one_zero_of_dvd`,
  `scale_one_eq_of_rem_eq`, `rem_eq_of_scale_one_eq`, `rem_eq_of_scale_basis_eq`,
  `dvd_of_scale_basis_zero`, `resid_zero_of_mod_p`, `packed_eval_coeff_add`),
- uniqueness (`packet_adic_digits_unique`) and recovery (`packet_adic_digits_recover`) of
  `f₀(Y)`-adic digits of degree `< a` in any monic packet of degree `D · a`,
- tower Hensel roots and embeddings for arbitrary (non-scalar) units `U₀`
  (`tower_root_unit`, `tower_inclusion_unit`, `tower_root_unit_of_residue_inv`,
  `tower_inclusion_unit_of_residue_inv`).

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded
  packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open MonicCoefficients (monic_unit_action monic_eval_self monic_eval_hom generator_power)

section Helpers

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem dvd_of_scale_one_zero (q F A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffZero q F)
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] dvd q (entry A i) := by
  have hz : Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffScale q F zero A :=
    h.eqTrans (coeff_scale_zero q F A hq).eqSymm
  have hs1 : Γ ⊢[PRAAx] entry (coeffScale q F one A) i ≐ rem (one * entry A i) q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q F one A i hi
  have hs0 : Γ ⊢[PRAAx] entry (coeffScale q F zero A) i ≐ rem (zero * entry A i) q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q F zero A i hi
  have r1 : Γ ⊢[PRAAx] rem (entry A i) q ≐ rem (one * entry A i) q :=
    congrAp2 remF (one_mul _).eqSymm (.eqRefl q)
  have r0 : Γ ⊢[PRAAx] rem (zero * entry A i) q ≐ zero :=
    (congrAp2 remF (zero_mul _) (.eqRefl q)).eqTrans (rem_zero q)
  exact r1.eqTrans (hs1.eqSymm.eqTrans ((entry_congr hz (.eqRefl i)).eqTrans (hs0.eqTrans r0)))

theorem scale_one_zero_of_dvd (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffZero q F := by
  have hvec : Γ ⊢[PRAAx] scalarVector q F one A ≐ scalarVector q F zero A := by
    refine packed_vectors_eq_of_entries F _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hi] with [hq] using [subst_scalarVector, subst_entry]
    ipra_scope i sh Δ shifting [q, F, A]
    have hd : Δ ⊢[PRAAx] dvd q' (entry A' i) := h.allOpen.wk.impE hi
    refine (scalar_vector_at q' F' one A' i hi).eqTrans ?_
    refine (congrAp2 remF (one_mul _) (.eqRefl q')).eqTrans ?_
    refine hd.eqTrans ?_
    refine (rem_zero q').eqSymm.eqTrans ?_
    refine (congrAp2 remF (zero_mul (entry A' i)).eqSymm (.eqRefl q')).eqTrans ?_
    exact (scalar_vector_at q' F' zero A' i hi).eqSymm
  rw [CoordinateCoefficients.coordinate_scale]
  refine hvec.eqTrans ?_
  rw [← CoordinateCoefficients.coordinate_scale]
  exact coeff_scale_zero q F A hq

omit [ModularCoefficients] in
theorem scale_one_eq_of_rem_eq (q F A B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      rem (entry (Syn.shift A) (var 0)) (Syn.shift q) ≐
        rem (entry (Syn.shift B) (var 0)) (Syn.shift q))) :
    Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffScale q F one B := by
  simp only [CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries F _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hi] using [subst_scalarVector, subst_entry]
  ipra_scope i sh Δ shifting [q, F, A, B]
  refine (scalar_vector_at q' F' one A' i hi).eqTrans ?_
  refine (congrAp2 remF (one_mul _) (.eqRefl q')).eqTrans ?_
  refine (h.allOpen.wk.impE hi).eqTrans ?_
  refine (congrAp2 remF (one_mul _).eqSymm (.eqRefl q')).eqTrans ?_
  exact (scalar_vector_at q' F' one B' i hi).eqSymm

omit [ModularCoefficients] in
theorem rem_eq_of_scale_one_eq (q F A B i : PTm n)
    (h : Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffScale q F one B)
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] rem (entry A i) q ≐ rem (entry B i) q := by
  have ha : Γ ⊢[PRAAx] entry (coeffScale q F one A) i ≐ rem (one * entry A i) q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q F one A i hi
  have hb : Γ ⊢[PRAAx] entry (coeffScale q F one B) i ≐ rem (one * entry B i) q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q F one B i hi
  exact (congrAp2 remF (one_mul _).eqSymm (.eqRefl q)).eqTrans
    (ha.eqSymm.eqTrans ((entry_congr h (.eqRefl i)).eqTrans
      (hb.eqTrans (congrAp2 remF (one_mul _) (.eqRefl q)))))

omit [ModularCoefficients] in
theorem rem_eq_of_scale_basis_eq (q F c₁ c₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] coeffScale q F c₁ (basis q F zero) ≐ coeffScale q F c₂ (basis q F zero)) :
    Γ ⊢[PRAAx] rem c₁ q ≐ rem c₂ q := by
  have h0F : Γ ⊢[PRAAx] lt zero F := lt_of_lt_of_le (le_refl one) hF
  have hb0 : Γ ⊢[PRAAx] entry (basis q F zero) zero ≐ one :=
    (basis_at q F zero zero hq h0F).eqTrans (eqb_of_eq (.eqRefl zero))
  have hs1 : Γ ⊢[PRAAx] entry (coeffScale q F c₁ (basis q F zero)) zero ≐ rem c₁ q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at q F c₁ (basis q F zero) zero h0F).eqTrans
      (congrAp2 remF ((congrMul (.eqRefl c₁) hb0).eqTrans ((mul_comm c₁ one).eqTrans (one_mul c₁))) (.eqRefl q))
  have hs2 : Γ ⊢[PRAAx] entry (coeffScale q F c₂ (basis q F zero)) zero ≐ rem c₂ q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at q F c₂ (basis q F zero) zero h0F).eqTrans
      (congrAp2 remF ((congrMul (.eqRefl c₂) hb0).eqTrans ((mul_comm c₂ one).eqTrans (one_mul c₂))) (.eqRefl q))
  exact hs1.eqSymm.eqTrans ((entry_congr h (.eqRefl zero)).eqTrans hs2)

theorem dvd_of_scale_basis_zero (q F c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] coeffScale q F c (basis q F zero) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] dvd q c := by
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F c (basis q F zero) ≐ coeffScale q F zero (basis q F zero) :=
    h.eqTrans (coeff_scale_zero q F (basis q F zero) pos).eqSymm
  exact (rem_eq_of_scale_basis_eq q F c zero hq hF hz).eqTrans (rem_zero q)

theorem resid_zero_of_mod_p (p F G r T y Z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (_hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] coeffScale p F one Z ≐ coeffZero p F) :
    let x := pairT (pairT p F) (packedEvalData p G r T y F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) Z x ≐ coeffZero p G := by
  have pos := le_trans Common.one_le_two hp
  have h' : Γ ⊢[PRAAx] scalarVector p F one Z ≐ coeffZero p F := by
    rw [← CoordinateCoefficients.coordinate_scale]
    exact h
  refine (compose_body projectBody packedEvalBody Z (pairT p F) (packedEvalData p G r T y F)).eqTrans ?_
  refine (congrInst2 packedEvalBody (project_body p F Z) (.eqRefl _)).eqTrans ?_
  refine (congrInst2 packedEvalBody h' (.eqRefl _)).eqTrans ?_
  exact (monic_eval_additive p G r T y F pos).andE₁

theorem packed_eval_coeff_add (q J r s X F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffAdd q F A B) ≐
      coeffAdd q J (packedEval q J r s X F A) (packedEval q J r s X F B) := by
  have madd := (monic_eval_additive q J r s X F hq).andE₂
  change Γ ⊢[PRAAx] Fm.all (Fm.all (homAdd packedEvalBody (Syn.shift (Syn.shift q))
    (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift J))
    (Syn.shift (Syn.shift (packedEvalData q J r s X F))) (var 1) (var 0))) at madd
  have h0 : Γ ⊢[PRAAx] homAdd packedEvalBody q F q J (packedEvalData q J r s X F) A B := by
    ipra_elims madd at [A, B] using [subst_homAdd]
  exact (monic_eval_at q J r s X F _).eqSymm.eqTrans
    (h0.eqTrans (sum_congr q J (monic_eval_at q J r s X F A) (monic_eval_at q J r s X F B)))

end Helpers

/-! ## Section 1: Y-adic Digit Uniqueness and General-Unit Tower Roots / Inclusions -/

section YAdicUniquenessAndUnitRoot

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Digit slice extracting `polyTrunc q F N (scalarImage q F N (entry B j)) a`. -/
def scalarDigitSlice : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let na := sndT (fstT (var 1))
  let B := sndT (var 1)
  polyTrunc (fstT qF) (sndT qF) (fstT na)
    (scalarImage (fstT qF) (sndT qF) (fstT na) (entry B (var 0))) (sndT na)

/-- Packed parameter data for `scalarDigitSlice`. -/
def scalarDigitData (q F N a B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT N a)) B
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst scalarDigitData

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem scalar_digit_slice_at (q F N a B j : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarDigitSlice j (scalarDigitData q F N a B) ≐
      polyTrunc q F N (scalarImage q F N (entry B j)) a := by
  ipra_eval [scalarDigitSlice, scalarDigitData, subst_polyTrunc, subst_scalarImage, subst_entry]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem poly_adic_eval_coeff_body_at (f : PTm 2) (q F R S X N G j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (polyAdicEvalCoeffBody f) j (polyAdicEvalCoeffData q F R S X N G x) ≐
      coeffMul q F R S (towerEval q F R S X N (inst2 f j x))
        (coeffPower q F R S (towerEval q F R S X N G) j) := by
  have hx : Γ ⊢[PRAAx] sndT (sndT (sndT (polyAdicEvalCoeffData q F R S X N G x))) ≐ x := by
    ipra_eval [polyAdicEvalCoeffData, polyAdicEvalData]
  ipra_eval [polyAdicEvalCoeffBody, polyAdicEvalCoeffData, polyAdicEvalData,
    subst_coeffMul, subst_towerEval, subst_coeffPower, subst_inst2]
  exact mul_pair_congr q F R S
    (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) (congrInst2 f (.eqRefl j) hx)) (.eqRefl _)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem jet_map_polyAdicEval (φ f g : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G k x₁ x₂ : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      jetMap φ (Syn.shift N) (Syn.shift x) (inst2 f (var 0) (Syn.shift x₁)) ≐
        inst2 g (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] jetMap φ N x (polyAdicEval f q₁ F₁ R₁ S₁ N G k x₁) ≐
      polyAdicEval g q₂ F₂ R₂ S₂ N (jetMap φ N x G) k x₂ := by
  have himp (m : PTm n) : Γ ⊢[PRAAx] le m k ⟶
      jetMap φ N x (polyAdicEval f q₁ F₁ R₁ S₁ N G m x₁) ≐
        polyAdicEval g q₂ F₂ R₂ S₂ N (jetMap φ N x G) m x₂ := by
    ipra_induct m using [subst_jetMap, subst_polyAdicEval]
    · ipra_enter [_hm] with [hom] using [subst_jetMap, subst_polyAdicEval, subst_coeffHom]
      exact (jet_map_congr φ _ _ (poly_adic_eval_zero f _ _ _ _ _ _ _)).eqTrans
        ((jet_map_zero φ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
          (poly_adic_eval_zero g _ _ _ _ _ _ _).eqSymm)
    · ipra_step [ih] with [hom] using [subst_jetMap, subst_polyAdicEval, subst_coeffHom]
      ipra_enter [hm'] with [ih, hom] using [subst_jetMap, subst_polyAdicEval, subst_coeffHom]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, k, x₁, x₂]
      have hlt : Δ ⊢[PRAAx] lt m' k' := hm'
      have prev := ih.impE (le_trans (le_succ_self m') hm')
      have hrow : Δ ⊢[PRAAx] jetMap φ N' x' (inst2 f m' x₁') ≐ inst2 g m' x₂' := by
        simpa only [Δ, m', q₁', F₁', R₁', S₁', q₂', F₂', R₂', S₂', x', N', G', k', x₁', x₂',
          sh, Syn.shift] using rows.allOpen.wk.wk.impE hlt
      refine (jet_map_congr φ _ _ (poly_adic_eval_succ f _ _ _ _ _ _ _ _)).eqTrans ?_
      refine (jet_map_add φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
      refine (jet_add_congr _ _ _ prev ?_).eqTrans
        (poly_adic_eval_succ g _ _ _ _ _ _ _ _).eqSymm
      refine (jet_map_mul φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
      exact jet_mul_congr _ _ _ _ _ hrow
        (jet_map_power φ _ _ _ _ _ _ _ _ _ _ _ _ hom)
  exact (himp k).impE (le_refl k)

omit [CoordinateCoefficients] in
private theorem scalar_digit_eval (q F R S X N a B j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyTrunc q F N (scalarImage q F N (entry B j)) a) ≐
      packedEval q F R S X a (entry B j) := by
  have pos := le_trans Common.one_le_two hq
  have jb : Γ ⊢[PRAAx] jetBound q F N (polyTrunc q F N (scalarImage q F N (entry B j)) a) a := by
    unfold jetBound
    ipra_enter [hi, ha] with [pos] using [subst_polyTrunc, subst_scalarImage, subst_entry]
    exact poly_trunc_high _ _ _ _ _ _ pos hi ha
  refine (tower_eval_bound q F R S X N _ a hq hF hR jb haN).eqTrans ?_
  refine (tower_eval_poly_trunc q F R S X N (scalarImage q F N (entry B j)) a pos hF haN).eqTrans ?_
  refine (scalar_right_congr q F one (tower_eval_packed q F R S X a N (entry B j) hq hF hR haN)).eqTrans ?_
  exact monic_eval_reduced q F R S X a (entry B j) pos

omit [ModularCoefficients] [MonicCoefficients] in
private theorem scale_one_eq_of_trunc_scalar_eq (q F N a u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (haN : Γ ⊢[PRAAx] le a N)
    (htr : Γ ⊢[PRAAx] polyTrunc q F N (scalarImage q F N u) a ≐
      polyTrunc q F N (scalarImage q F N v) a) :
    Γ ⊢[PRAAx] coeffScale q a one u ≐ coeffScale q a one v := by
  have pos := le_trans Common.one_le_two hq
  refine scale_one_eq_of_rem_eq q a u v ?_
  ipra_enter [hi] with [hq, hF, haN, htr, pos] using [subst_polyTrunc, subst_scalarImage]
  ipra_scope i sh Δ shifting [q, F, N, a, u, v]
  have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_lt_of_le hi haN
  have h1 := (poly_trunc_low q' F' N' _ a' i hiN hi).eqSymm.eqTrans
    ((entry_congr htr (.eqRefl i)).eqTrans (poly_trunc_low q' F' N' _ a' i hiN hi))
  have hs1 := scalar_image_at q' F' N' u' i hiN
  have hs2 := scalar_image_at q' F' N' v' i hiN
  have heq_b : Δ ⊢[PRAAx] coeffScale q' F' (entry u' i) (basis q' F' zero) ≐
      coeffScale q' F' (entry v' i) (basis q' F' zero) :=
    (coeff_scale_one_scale q' F' _ _ pos).eqSymm.eqTrans
      ((scalar_right_congr q' F' one hs1.eqSymm).eqTrans
        (h1.eqTrans ((scalar_right_congr q' F' one hs2).eqTrans
          (coeff_scale_one_scale q' F' _ _ pos))))
  exact rem_eq_of_scale_basis_eq q' F' _ _ hq hF heq_b

/-- Uniqueness of `g`-adic digits in a monic packet of degree `D · a`: if two length-`D`
sequences of `E`-vectors (`B₁, B₂`) represent the same packet element in `(ℤ/q)[Y]/(R)` via
`∑_{j<D} (packedEval Y a (B_i j)) · g(Y)^j`, then `B₁ j` and `B₂ j` agree modulo `q` on all
coordinates `< a`. -/
theorem packet_adic_digits_unique (q S₂ F R S N g a D B₁ B₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (hDN : Γ ⊢[PRAAx] lt F N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hEq :
      let Y := basis q F one
      let gY := packedEval q F R S Y (succ a) g
      Γ ⊢[PRAAx] towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B₁) ≐
        towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B₂)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B₁) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B₂) (var 0))) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  let r₂ := weightedRoot q zero zero
  have hR₂ : Γ ⊢[PRAAx] lt r₂ (pw q two) := weighted_root_lt q zero two zero pos h12
  let Y := basis q F one
  let gY := packedEval q F R S Y (succ a) g
  let φ := packedEvalBody
  let x_sc := packedEvalData q F R S (coeffZero q F) two
  have hom_sc : Γ ⊢[PRAAx] coeffHom φ q two r₂ S₂ q F R S x_sc :=
    scalar_hom q S₂ F R S hq hF1 hR
  have hG_sc : Γ ⊢[PRAAx] jetMap φ N x_sc (scalarImage q two N g) ≐ scalarImage q F N g :=
    jet_map_scalar_image φ q two r₂ S₂ q F R S x_sc N g hq h12 hR₂ hq hF1 hR hom_sc
  have hG_F : Γ ⊢[PRAAx] polyMonic q F R S N (scalarImage q F N g) a := by
    have pm := jet_map_polyMonic φ q two r₂ S₂ q F R S x_sc N (scalarImage q two N g) a
      hq h12 hR₂ hq hF1 hR hom_sc hG
    exact poly_monic_congr q F R S N a hG_sc pm
  have haDF : Γ ⊢[PRAAx] a * D ≐ F := (mul_comm a D).eqTrans hFD
  have hFaN : Γ ⊢[PRAAx] le (a * D) N := le_of_lt (lt_congr haDF.eqSymm (.eqRefl N) hDN)
  have haN : Γ ⊢[PRAAx] le a N :=
    le_trans (le_congr ((mul_comm a one).eqTrans (one_mul a)) (.eqRefl (a * D))
      (Common.mul_le_mul (le_refl a) hD)) hFaN
  have hsaN : Γ ⊢[PRAAx] le (succ a) N :=
    lt_of_le_of_lt (le_congr ((mul_comm a one).eqTrans (one_mul a)) haDF
      (Common.mul_le_mul (le_refl a) hD)) hDN
  have hg_tr : Γ ⊢[PRAAx] polyTrunc q two N (scalarImage q two N g) (succ a) ≐ scalarImage q two N g :=
    hG.andE₂.andE₁
  have g_eval : Γ ⊢[PRAAx] towerEval q F R S Y N (scalarImage q F N g) ≐ gY := by
    have jb : Γ ⊢[PRAAx] jetBound q F N (scalarImage q F N g) (succ a) := by
      unfold jetBound
      ipra_enter [hi, hsi] with [pos, hG_F] using [subst_scalarImage]
      exact poly_entry_zero_of_trunc _ _ _ _ _ _ pos hG_F.andE₂.andE₁ hi hsi
    refine (tower_eval_bound q F R S Y N (scalarImage q F N g) (succ a) hq hF1 hR jb hsaN).eqTrans ?_
    exact tower_eval_packed q F R S Y (succ a) N g hq hF1 hR hsaN
  have side_id (B : PTm n) :
      let P := polyAdicEval scalarDigitSlice q two r₂ S₂ N (scalarImage q two N g) D (scalarDigitData q two N a B)
      (Γ ⊢[PRAAx] jetMap φ N x_sc P ≐
          polyAdicEval scalarDigitSlice q F R S N (scalarImage q F N g) D (scalarDigitData q F N a B)) ∧
        (Γ ⊢[PRAAx] polyTrunc q two N P F ≐ P) ∧
        (Γ ⊢[PRAAx] towerEval q F R S Y N (jetMap φ N x_sc P) ≐
          coeffScale q F one (constantCoordinates N P)) ∧
        (Γ ⊢[PRAAx] towerEval q F R S Y N (jetMap φ N x_sc P) ≐
          towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B)) := by
    intro P
    have hdig2 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
        polyTrunc (Syn.shift q) (Syn.shift two) (Syn.shift N)
          (inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q two N a B))) (Syn.shift a) ≐
        inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q two N a B))) := by
      ipra_enter [_hj] with [pos] using [subst_polyTrunc, subst_inst2, subst_scalarDigitData]
      ipra_scope j sh Δ shifting [q, N, a, B]
      have hs := scalar_digit_slice_at (Γ := Δ) q' two N' a' B' j
      exact (poly_trunc_congr q' two N' hs (.eqRefl a')).eqTrans
        ((poly_trunc_idemp q' two N' _ a' pos).eqTrans hs.eqSymm)
    have hP_tr : Γ ⊢[PRAAx] polyTrunc q two N P F ≐ P :=
      (poly_trunc_congr q two N (.eqRefl P) haDF.eqSymm).eqTrans
        (poly_adic_eval_trunc scalarDigitSlice q two r₂ S₂ N (scalarImage q two N g) a D
          (scalarDigitData q two N a B) hq h12 hR₂ hg_tr hdig2)
    have hP_map1 : Γ ⊢[PRAAx] jetMap φ N x_sc P ≐
        polyAdicEval scalarDigitSlice q F R S N (jetMap φ N x_sc (scalarImage q two N g)) D
          (scalarDigitData q F N a B) := by
      refine jet_map_polyAdicEval φ scalarDigitSlice scalarDigitSlice
        q two r₂ S₂ q F R S x_sc N (scalarImage q two N g) D
        (scalarDigitData q two N a B) (scalarDigitData q F N a B) hom_sc ?_
      ipra_enter [_hj] with [hq, h12, hR₂, hF1, hR, hom_sc]
        using [subst_jetMap, subst_inst2, subst_scalarDigitData, subst_weightedRoot,
          subst_packedEvalData, subst_coeffZero]
      ipra_scope j sh Δ shifting [q, F, R, S, N, a, B, r₂, S₂, x_sc]
      have h1 := jet_map_congr φ N' x_sc' (scalar_digit_slice_at (Γ := Δ) q' two N' a' B' j)
      have h2 := jet_map_polyTrunc φ q' two r₂' S₂' q' F' R' S' x_sc' N'
        (scalarImage q' two N' (entry B' j)) a' hq h12 hR₂ hq hF1 hR hom_sc
      have h3 := poly_trunc_congr q' F' N'
        (jet_map_scalar_image φ q' two r₂' S₂' q' F' R' S' x_sc' N' (entry B' j)
          hq h12 hR₂ hq hF1 hR hom_sc) (.eqRefl a')
      exact h1.eqTrans (h2.eqTrans (h3.eqTrans (scalar_digit_slice_at (Γ := Δ) q' F' N' a' B' j).eqSymm))
    have hP_map : Γ ⊢[PRAAx] jetMap φ N x_sc P ≐
        polyAdicEval scalarDigitSlice q F R S N (scalarImage q F N g) D (scalarDigitData q F N a B) := by
      refine hP_map1.eqTrans ?_
      ipra_rw [hG_sc] using [subst_polyAdicEval]
    have h_sc : Γ ⊢[PRAAx] towerEval q F R S Y N (jetMap φ N x_sc P) ≐
        coeffScale q F one (constantCoordinates N P) :=
      (scalar_jet_eval q F R S Y N P F hq hF1 hR hP_tr (le_of_lt hDN)).eqTrans
        (monic_eval_self q F R S _ hq hF hR)
    have hdigF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
        polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
          (inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q F N a B))) (Syn.shift a) ≐
        inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q F N a B))) := by
      ipra_enter [_hj] with [pos] using [subst_polyTrunc, subst_inst2, subst_scalarDigitData]
      ipra_scope j sh Δ shifting [q, F, N, a, B]
      have hs := scalar_digit_slice_at (Γ := Δ) q' F' N' a' B' j
      exact (poly_trunc_congr q' F' N' hs (.eqRefl a')).eqTrans
        ((poly_trunc_idemp q' F' N' _ a' pos).eqTrans hs.eqSymm)
    have h_ev1 : Γ ⊢[PRAAx] towerEval q F R S Y N (jetMap φ N x_sc P) ≐
        coeffSum (polyAdicEvalCoeffBody scalarDigitSlice) q F D
          (polyAdicEvalCoeffData q F R S Y N (scalarImage q F N g) (scalarDigitData q F N a B)) :=
      (tower_eval_congr q F R S (.eqRefl Y) (.eqRefl N) hP_map).eqTrans
        (poly_adic_eval_at_coeff scalarDigitSlice q F R S Y N (scalarImage q F N g) a D
          (scalarDigitData q F N a B) hq hF1 hR hG_F ha hFaN hdigF)
    have h_ev2 : Γ ⊢[PRAAx]
        coeffSum (polyAdicEvalCoeffBody scalarDigitSlice) q F D
          (polyAdicEvalCoeffData q F R S Y N (scalarImage q F N g) (scalarDigitData q F N a B)) ≐
        towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B) := by
      unfold towerEval towerTail
      refine fold_congr _ _ q F D _ _ ?_
      ipra_enter [hj] with [hq, hF1, hR, haN, g_eval, pos]
        using [subst_polyAdicEvalCoeffData, subst_scalarDigitData, subst_crossData, subst_jetMap,
          subst_packedEvalData, pw]
      ipra_scope j sh Δ shifting [q, F, R, S, Y, N, g, a, B, D, gY]
      refine (poly_adic_eval_coeff_body_at scalarDigitSlice q' F' R' S' Y' N'
        (scalarImage q' F' N' g') j (scalarDigitData q' F' N' a' B')).eqTrans ?_
      refine (mul_pair_congr q' F' R' S'
        ((tower_eval_congr q' F' R' S' (.eqRefl Y') (.eqRefl N')
          (scalar_digit_slice_at (Γ := Δ) q' F' N' a' B' j)).eqTrans
          (scalar_digit_eval q' F' R' S' Y' N' a' B' j hq hF1 hR haN))
        (coeff_power_congr q' F' R' S' g_eval (.eqRefl j))).eqTrans ?_
      refine (coeff_mul_comm q' F' R' S' _ _ pos hF1).eqTrans ?_
      refine (mul_pair_congr q' F' R' S' (.eqRefl _) ?_).eqTrans
        (tower_summand q' F' R' S' gY' (jetMap packedEvalBody D' (packedEvalData q' F' R' S' Y' a') B') j).eqSymm
      exact (monic_eval_at q' F' R' S' Y' a' (entry B' j)).eqSymm.eqTrans
        (jet_map_at packedEvalBody D' (packedEvalData q' F' R' S' Y' a') B' j hj).eqSymm
    exact ⟨hP_map, hP_tr, h_sc, h_ev1.eqTrans h_ev2⟩
  let P₁ := polyAdicEval scalarDigitSlice q two r₂ S₂ N (scalarImage q two N g) D (scalarDigitData q two N a B₁)
  let P₂ := polyAdicEval scalarDigitSlice q two r₂ S₂ N (scalarImage q two N g) D (scalarDigitData q two N a B₂)
  have ⟨hMap1, hTr1, hSc1, hEv1⟩ := side_id B₁
  have ⟨hMap2, hTr2, hSc2, hEv2⟩ := side_id B₂
  have hSc_eq : Γ ⊢[PRAAx] coeffScale q F one (constantCoordinates N P₁) ≐
      coeffScale q F one (constantCoordinates N P₂) :=
    hSc1.eqSymm.eqTrans (hEv1.eqTrans (hEq.eqTrans (hEv2.eqSymm.eqTrans hSc2)))
  have hMap_eq : Γ ⊢[PRAAx] jetMap φ N x_sc P₁ ≐ jetMap φ N x_sc P₂ := by
    have hM1_tr : Γ ⊢[PRAAx]
        polyTrunc q F N (jetMap packedEvalBody N (packedEvalData q F R S (coeffZero q F) two) P₁) F ≐
          jetMap packedEvalBody N (packedEvalData q F R S (coeffZero q F) two) P₁ :=
      (jet_map_polyTrunc φ q two r₂ S₂ q F R S x_sc N P₁ F
        hq h12 hR₂ hq hF1 hR hom_sc).eqSymm.eqTrans (jet_map_congr φ N x_sc hTr1)
    have hM2_tr : Γ ⊢[PRAAx]
        polyTrunc q F N (jetMap packedEvalBody N (packedEvalData q F R S (coeffZero q F) two) P₂) F ≐
          jetMap packedEvalBody N (packedEvalData q F R S (coeffZero q F) two) P₂ :=
      (jet_map_polyTrunc φ q two r₂ S₂ q F R S x_sc N P₂ F
        hq h12 hR₂ hq hF1 hR hom_sc).eqSymm.eqTrans (jet_map_congr φ N x_sc hTr2)
    dsimp only [φ, x_sc] at hM1_tr hM2_tr ⊢
    refine poly_eq_of_entries q F N _ _ (poly_red_of_trunc q F N _ F pos hM1_tr)
      (poly_red_of_trunc q F N _ F pos hM2_tr) ?_
    ipra_enter [hi] with [hq, hF1, hR, hSc_eq, hM1_tr, hM2_tr, pos]
      using [subst_jetMap, subst_constantCoordinates, subst_packedEvalData, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, N, P₁, P₂]
    ipra_cases (lt_or_le i F') as [hlo, hhi] with [hq, hF1, hR, hSc_eq, hM1_tr, hM2_tr, pos, hi]
    · have hrem := rem_eq_of_scale_one_eq q' F' (constantCoordinates N' P₁')
        (constantCoordinates N' P₂') i hSc_eq hlo
      have sj1 := scalar_jet_image_at q' F' R' S' N' P₁' i hq hF1 hR hi
      have sj2 := scalar_jet_image_at q' F' R' S' N' P₂' i hq hF1 hR hi
      refine sj1.eqTrans ((scalar_image_at q' F' N' _ i hi).eqTrans ?_)
      refine ((coeff_scale_rem q' F' _ _ pos).eqTrans ?_).eqTrans
        ((scalar_image_at q' F' N' _ i hi).eqSymm.eqTrans sj2.eqSymm)
      exact (coeff_scale_congr_scalar q' F' _ hrem).eqTrans (coeff_scale_rem q' F' _ _ pos).eqSymm
    · exact (poly_entry_zero_of_trunc q' F' N' _ F' i pos hM1_tr hi hhi).eqTrans
        (poly_entry_zero_of_trunc q' F' N' _ F' i pos hM2_tr hi hhi).eqSymm
  have hEval_eq : Γ ⊢[PRAAx]
      polyAdicEval scalarDigitSlice q F R S N (scalarImage q F N g) D (scalarDigitData q F N a B₁) ≐
      polyAdicEval scalarDigitSlice q F R S N (scalarImage q F N g) D (scalarDigitData q F N a B₂) :=
    hMap1.eqSymm.eqTrans (hMap_eq.eqTrans hMap2)
  have hdig (B : PTm n) : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q F N a B))) (Syn.shift a) ≐
      inst2 scalarDigitSlice (var 0) (Syn.shift (scalarDigitData q F N a B))) := by
    ipra_enter [_hj] with [pos] using [subst_polyTrunc, subst_inst2, subst_scalarDigitData]
    ipra_scope j sh Δ shifting [q, F, N, a, B]
    have hs := scalar_digit_slice_at (Γ := Δ) q' F' N' a' B' j
    exact (poly_trunc_congr q' F' N' hs (.eqRefl a')).eqTrans
      ((poly_trunc_idemp q' F' N' _ a' pos).eqTrans hs.eqSymm)
  have hu := poly_adic_eval_unique scalarDigitSlice scalarDigitSlice q F R S N
    (scalarImage q F N g) a D (scalarDigitData q F N a B₁) (scalarDigitData q F N a B₂)
    hq hF1 hR hG_F ha hFaN (hdig B₁) (hdig B₂) hEval_eq
  ipra_enter [hj] with [hq, hF1, haN] using [subst_coeffScale, subst_entry, subst_scalarDigitData]
  ipra_scope j sh Δ shifting [q, F, N, a, D, B₁, B₂]
  have hu_j : Δ ⊢[PRAAx]
      polyTrunc q' F' N' (scalarImage q' F' N' (entry B₁' j)) a' ≐
        polyTrunc q' F' N' (scalarImage q' F' N' (entry B₂' j)) a' := by
    have hs1 := scalar_digit_slice_at (Γ := Δ) q' F' N' a' B₁' j
    have hs2 := scalar_digit_slice_at (Γ := Δ) q' F' N' a' B₂' j
    have hinst : Δ ⊢[PRAAx]
        inst2 scalarDigitSlice j (scalarDigitData q' F' N' a' B₁') ≐
          inst2 scalarDigitSlice j (scalarDigitData q' F' N' a' B₂') := by
      simpa only [Δ, j, q', F', N', a', D', B₁', B₂', sh, Syn.shift, subst_scalarDigitData] using
        hu.allOpen.wk.impE hj
    exact hs1.eqSymm.eqTrans (hinst.eqTrans hs2)
  exact scale_one_eq_of_trunc_scalar_eq q' F' N' a' (entry B₁' j) (entry B₂' j) hq hF1 haN hu_j

private def adicDigitsSlice : PTm 2 :=
  let qS₂N := fstT (fstT (var 1))
  let gac := sndT (fstT (var 1))
  adicDigits (fstT qS₂N) (fstT (sndT qS₂N)) (sndT (sndT qS₂N))
    (fstT gac) (fstT (sndT gac)) (sndT (sndT gac)) (sndT (var 1)) (var 0)

/-- Table of `D` scalar `g`-adic digit sequences of `c` modulo `q`. -/
def adicDigitsTable (q S₂ N g a c D : PTm n) : PTm n :=
  sequence adicDigitsSlice D (pairT (pairT (pairT q (pairT S₂ N)) (pairT g (pairT a c))) D)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst adicDigitsTable [subst_sequence]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem adic_digits_table_at (q S₂ N g a c D j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (adicDigitsTable q S₂ N g a c D) j ≐ adicDigits q S₂ N g a c D j := by
  refine (sequence_decode adicDigitsSlice hj).eqTrans ?_
  ipra_eval [adicDigitsSlice, subst_adicDigits]

/-- Recovery of `g`-adic digits: if `c` equals `∑_{j<D} packedEval Y a (B j) · g(Y)^j`, then
`adicDigits q S₂ N g a c D j` agrees modulo `q` with `B j` on coordinates `< a`. -/
theorem packet_adic_digits_recover (q S₂ F R S N g a c D B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (hDN : Γ ⊢[PRAAx] lt F N)
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hEq :
      let Y := basis q F one
      let gY := packedEval q F R S Y (succ a) g
      Γ ⊢[PRAAx] coeffScale q F one c ≐
        towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (adicDigits (Syn.shift q) (Syn.shift S₂)
        (Syn.shift N) (Syn.shift g) (Syn.shift a) (Syn.shift c) (Syn.shift D) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))) := by
  let Y := basis q F one
  let gY := packedEval q F R S Y (succ a) g
  let T₁ := adicDigitsTable q S₂ N g a c D
  have hrows : Γ ⊢[PRAAx]
      towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) T₁) ≐
        towerEval q F R S gY D (adicRows q S₂ F R S Y N g a c D) := by
    dsimp only [T₁]
    unfold towerEval towerTail
    refine fold_congr _ _ q F D _ _ ?_
    ipra_enter [hj] using [subst_crossData, subst_jetMap, subst_adicDigitsTable, subst_adicDigits,
      subst_adicRows, subst_packedEvalData]
    ipra_scope j sh Δ shifting [q, S₂, F, R, S, N, g, a, c, D, Y, gY]
    let T₁' := adicDigitsTable q' S₂' N' g' a' c' D'
    have h1 := tower_summand (Γ := Δ) q' F' R' S' gY'
      (jetMap packedEvalBody D' (packedEvalData q' F' R' S' Y' a') T₁') j
    have h2 := tower_summand (Γ := Δ) q' F' R' S' gY' (adicRows q' S₂' F' R' S' Y' N' g' a' c' D') j
    have h3 := (jet_map_at packedEvalBody D' (packedEvalData q' F' R' S' Y' a') T₁' j hj).eqTrans
      ((congrInst2 packedEvalBody (adic_digits_table_at q' S₂' N' g' a' c' D' j hj) (.eqRefl _)).eqTrans
        ((monic_eval_at q' F' R' S' Y' a' (adicDigits q' S₂' N' g' a' c' D' j)).eqTrans
          (adic_rows_at q' S₂' F' R' S' Y' N' g' a' c' D' j hj).eqSymm))
    exact h1.eqTrans ((mul_pair_congr q' F' R' S' (.eqRefl _) h3).eqTrans h2.eqSymm)
  have haDF : Γ ⊢[PRAAx] a * D ≐ F := (mul_comm a D).eqTrans hFD
  have haDN : Γ ⊢[PRAAx] lt (a * D) N := lt_congr haDF.eqSymm (.eqRefl N) hDN
  have hsum : Γ ⊢[PRAAx]
      towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) T₁) ≐
      towerEval q F R S gY D (jetMap packedEvalBody D (packedEvalData q F R S Y a) B) :=
    hrows.eqTrans ((packet_adic_rows q S₂ F R S N g a c D hq hF hR hG haDF haDN).eqSymm.eqTrans hEq)
  have hu := packet_adic_digits_unique q S₂ F R S N g a D T₁ B hq hF hR ha hD hFD hDN hG hsum
  ipra_enter [hj] using [subst_coeffScale, subst_adicDigitsTable, subst_adicDigits, subst_entry]
  ipra_scope j sh Δ shifting [q, S₂, N, g, a, c, D, B, T₁]
  have hu_j : Δ ⊢[PRAAx]
      coeffScale q' a' one (entry T₁' j) ≐ coeffScale q' a' one (entry B' j) := by
    simpa only [Δ, j, q', S₂', N', g', a', c', D', B', T₁', sh, Syn.shift] using hu.allOpen.wk.impE hj
  have hT₁_eq : Δ ⊢[PRAAx] T₁' ≐ adicDigitsTable q' S₂' N' g' a' c' D' := by
    dsimp only [T₁', T₁, sh, Syn.shift]
    rw [subst_adicDigitsTable]
    exact .eqRefl _
  exact (scalar_right_congr q' a' one
    ((entry_congr hT₁_eq (.eqRefl j)).eqTrans
      (adic_digits_table_at q' S₂' N' g' a' c' D' j hj)).eqSymm).eqTrans hu_j

section GeneralUnitRoot

variable [PackedMonicCoefficients]

/-- Tower Hensel root for an arbitrary unit `U0` of the tower packet (`U0 · V = 1`). -/
theorem tower_root_unit (p k F N A D E a S T U0 V S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let b0 := towerCofactor p q F R S S₂ N A a one E a V
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0))
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U := newtonInv q F R S (succ a) A Y u0 (D * k)
    let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 ⋏
      coeffScale q F one W ≐ W ⋏
      packedEval q F R S W (succ a) A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W (succ a) A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F Y (coeffMul q F R S X C) := by
  intro q R Y X u0 b0 W U C
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have sep := tower_separable p q F N A D E a S T U0 V S₂ s
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size ha hIE haN lead high inv sepk
  exact tower_root p k F N A D a S U0 u0 b0 hq hF hFD size haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
    (monic_eval_reduced q F R S Y a s posq) sep

/-- Embedding `E = (ℤ/q)[w]/(f₀) → 𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` for an arbitrary unit `U0`
with inverse `V`. -/
theorem tower_inclusion_unit (p k F N A D E a S S0 T U0 V S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) := by
  intro q R u0 W R0
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have sep := tower_separable p q F N A D E a S T U0 V S₂ s
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size ha hIE haN lead high inv sepk
  exact tower_inclusion p k F N A D a S S0 U0 u0
    (towerCofactor p q F R S S₂ N A a one E a V
      (coeffSub q F (coeffUnit q F R S)
        (coeffMul q F R S (packedDeriv q F R S (basis q F one) (succ a) A) u0)))
    hq hF hFD size ha haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
    hA1 (monic_eval_reduced q F R S (basis q F one) a s posq) sep

/-- Tower Hensel root for a general unit `U0` whose residue modulo `p` has inverse `w0` in `k`. -/
theorem tower_root_unit_of_residue_inv (p k F N A D E a S T U0 w0 S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY (packedEval q F R S Y (succ a) A)
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    let V := coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)
    let u0 := packedEval q F R S Y a s
    let b0 := towerCofactor p q F R S S₂ N A a one E a V
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0))
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U := newtonInv q F R S (succ a) A Y u0 (D * k)
    let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 ⋏
      coeffScale q F one W ≐ W ⋏
      packedEval q F R S W (succ a) A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W (succ a) A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F Y (coeffMul q F R S X C) := by
  intro q R Y X d tY H m G h₂ V u0 b0 W U C
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have inv := tower_parameter_unit p k F N A D E a S T U0 S₂ w0
    hp hk hF hFD size ha hIE haN lead high resid
  exact tower_root_unit p k F N A D E a S T U0 V S₂ s
    hp hk hF hFD size ha hIE haN hA1 high inv sepk

/-- Embedding `E = (ℤ/q)[w]/(f₀) → 𝒜'` for a general unit `U0` whose residue modulo `p` has
inverse `w0` in `k`. -/
theorem tower_inclusion_unit_of_residue_inv (p k F N A D E a S S0 T U0 w0 S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) := by
  intro q R u0 W R0
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have inv := tower_parameter_unit p k F N A D E a S T U0 S₂ w0
    hp hk hF hFD size ha hIE haN lead high resid
  exact tower_inclusion_unit p k F N A D E a S S0 T U0 _ S₂ s
    hp hk hF hFD size ha hIE haN hA1 high inv sepk

end GeneralUnitRoot

end YAdicUniquenessAndUnitRoot

#print axioms dvd_of_scale_one_zero
#print axioms scale_one_zero_of_dvd
#print axioms scale_one_eq_of_rem_eq
#print axioms rem_eq_of_scale_one_eq
#print axioms rem_eq_of_scale_basis_eq
#print axioms dvd_of_scale_basis_zero
#print axioms resid_zero_of_mod_p
#print axioms packed_eval_coeff_add
#print axioms packet_adic_digits_unique
#print axioms packet_adic_digits_recover
#print axioms tower_root_unit
#print axioms tower_inclusion_unit
#print axioms tower_root_unit_of_residue_inv
#print axioms tower_inclusion_unit_of_residue_inv

end LeanProofs.IPRA.Algebra.FiniteSeries
