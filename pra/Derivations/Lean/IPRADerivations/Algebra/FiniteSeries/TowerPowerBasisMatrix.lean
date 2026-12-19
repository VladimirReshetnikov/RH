import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Algebra.FiniteSeries.TowerFourSiteNetwork

/-! # Power-Basis Matrix Certificate, Automatic Monic Relation Lift, and Proposition `fr:prop:monic`

Completes Change 6 (`TowerMonic`, Proposition `fr:prop:monic` in `sections/rh_field.tex` and
`tests/four_site.py` `test_power_basis`) in iPRA outside `GRH/` with zero `GRH/` imports and zero
custom axioms:

1. **Finite-Range Right-to-Left Mod-`p` Inverse (`ModPRightToLeftInverse`)**:
   Bijects `1`-reduced mod-`p` vectors of width `F` with `[0, p^F)` via `packResidueVector` /
   `residueWordVector` (`pack_residue_word_vector`, `pack_residue_congr_scale_one`,
   `pack_residue_eq_zero_iff`) and applies `Foundations.BoundedInverse.bounded_right_of_left_inv`
   to prove that any mod-`p`-congruent map `Ψ₀` satisfying `modPRightInv` automatically satisfies
   `modPLeftInv` (`mod_p_left_inv_of_right_inv`).
2. **Automatic Degree-`F` Monic Relation & Power-Basis Matrix Certificate
   (`PowerBasisMatrixCertificate`)**:
   Constructs `powerBasisRelation` directly from `padicLift` (eliminating `R_alt`, `hR`, and `root`
   as hypotheses in `power_basis_relation_spec` and `tower_auto_monic_presentation_iso`), defines
   `powerBasisMatrix` (`[1, X, ..., X^(F-1)]`) and mod-`p` matrix-vector multiplication `modMatVec`,
   and proves that any `F`-column table `M` satisfying `(powerBasisMatrix) · M ≡ I_F (mod p)`
   yields a full two-sided monic presentation isomorphism modulo `p^k`
   (`power_basis_matrix_monic_iso`) and normalized word-read transport
   (`power_basis_matrix_normalized_read`).
3. **Unconditional Algebraic Proposition `fr:prop:monic` (`TowerGammaPowerBasis`)**:
   For any tower `𝒜' = (ℤ/p^k)[Y]/(f₀(Y)^D - p U₀)` over prime `p` with separable monic `f₀` of
   degree `a`, unit `U₀`, and Frobenius period `m` (`p^m ≥ D`, `w₀^(p^m) = w₀` in `k`), constructs
   an explicit parameter-uniform mod-`p` inverse `(towerFrobInvBody, towerFrobInvData)` for
   `γ = W + X` via the `E`-basis extractor `towerEDigits` at `k = 1`, proving unconditionally that
   `1, γ, ..., γ^(F-1)` is a `(ℤ/p^k)`-basis of `𝒜'` and that `(ℤ/p^k)[T]/(P_γ(T)) ≅ 𝒜'`
   (`tower_gamma_power_basis_iso`).
4. **Concrete Four-Site Single-Generator `γ`-Power-Basis Realization (`FourSiteGammaPowerBasis`)**:
   Instantiates Proposition `fr:prop:monic` on the concrete four-site algebra
   `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)` (`F = 32`), proves `γ^8 ≠ 3 • U₀` while `X_alt^8 = 3 • U_alt`
   (`four_site_gamma_pow8_ne_three`, `four_site_gamma_power_basis_iso`), and transports all 35
   degree-`4` normalized word reads unconditionally to the single-generator `γ`-power-basis packet
   (`four_site_gamma_power_basis_all35_read`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto boundedRange subst_boundedInto boundedLeftInv subst_boundedLeftInv
   bounded_left_inv_at bounded_right_of_left_inv)
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (code evT code_zero code_succ entry_dB curry_ev rem_of_lt dg_lt)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul')
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (dvd_trans_all)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody basis_at quotientVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt decode_packed_vector)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedDeterminant
  (residueWordVector residue_word_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply select)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open MonicCoefficients
  (monic_unit_action monic_eval_self monic_eval_basis generator_power generator_vector
   coordinate_basis_sum coordinate_basis_at)

/-! ## Section 1: Finite-Range Right-to-Left Mod-`p` Inverse -/

section ModPRightToLeftInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem word_eq_of_digits (p F u₁ u₂ : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hu₁ : Γ ⊢[PRAAx] lt u₁ (pw p F))
    (hu₂ : Γ ⊢[PRAAx] lt u₂ (pw p F))
    (hdig : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      digit (Syn.shift p) (Syn.shift u₁) (var 0) ≐ digit (Syn.shift p) (Syn.shift u₂) (var 0))) :
    Γ ⊢[PRAAx] u₁ ≐ u₂ := by
  have hpos : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have hcode (K : PTm n) : Γ ⊢[PRAAx] le K F ⟶
      code evT K p (pairT p u₁) ≐ code evT K p (pairT p u₂) := by
    ipra_induct K using [Foundations.FiniteSetExponential.code, subst_ap2, subst_pairT]
    · exact .impI ((code_zero evT p (pairT p u₁)).eqTrans (code_zero evT p (pairT p u₂)).eqSymm)
    · ipra_step [ih] with [hpos] using [Foundations.FiniteSetExponential.code, subst_ap2, subst_pairT]
      ipra_enter [hkF] with [ih, hpos] using [Foundations.FiniteSetExponential.code, subst_ap2, subst_pairT]
      ipra_scope k sh Δ shifting [p, F, u₁, u₂]
      have ih' := ih.impE (le_trans (le_succ_self k) hkF)
      have hd : Δ ⊢[PRAAx] digit p' u₁' k ≐ digit p' u₂' k := hdig.allOpen.wk2.impE hkF
      have he₁ := entry_dB (Γ := Δ) hpos k u₁'
      have he₂ := entry_dB (Γ := Δ) hpos k u₂'
      have hterm : Δ ⊢[PRAAx] rem (inst2 evT k (pairT p' u₁')) p' ≐
          rem (inst2 evT k (pairT p' u₂')) p' :=
        he₁.eqTrans (hd.eqTrans he₂.eqSymm)
      exact (code_succ evT k p' (pairT p' u₁')).eqTrans
        ((congrAdd (congrMul hterm (.eqRefl (pw p' k))) ih').eqTrans
          (code_succ evT k p' (pairT p' u₂')).eqSymm)
  exact (curry_ev hpos hu₁).eqSymm.eqTrans
    (((hcode F).impE (le_refl F)).eqTrans (curry_ev hpos hu₂))

/-- Packing `residueWordVector p F c` back into base `p` recovers `c` for every `c < p^F`. -/
theorem pack_residue_word_vector (p F c : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] lt c (pw p F)) :
    Γ ⊢[PRAAx] packResidueVector p F (residueWordVector p F c) ≐ c := by
  have hlt := pack_residue_vector_lt p F (residueWordVector p F c) hp
  refine word_eq_of_digits p F _ c hp hlt hc ?_
  ipra_enter [hj] with [hp] using [digit, subst_packResidueVector, residueWordVector, subst_digitRows, rem, quo, pw]
  ipra_scope j sh Δ shifting [p, F, c]
  have hpos : Δ ⊢[PRAAx] p' ≐ succ (pred p') := Common.pos_of_one_le hp
  refine (pack_residue_vector_at p' F' (residueWordVector p' F' c') j hp hj).eqTrans ?_
  refine (congrAp2 remF (residue_word_vector_at p' F' c' j hj) (.eqRefl p')).eqTrans ?_
  exact rem_of_lt hpos (dg_lt hpos j c')

section WithCoords

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]

omit [ModularCoefficients] in
/-- `packResidueVector p F` depends only on `coeffScale p F one`. -/
theorem pack_residue_congr_scale_one (p F A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] packResidueVector p F A ≐ packResidueVector p F B := by
  refine word_eq_of_digits p F _ _ hp (pack_residue_vector_lt p F A hp) (pack_residue_vector_lt p F B hp) ?_
  ipra_enter [hj] with [hp, h] using [digit, subst_packResidueVector, subst_coeffScale, rem, quo, pw]
  ipra_scope j sh Δ shifting [p, F, A, B]
  exact (pack_residue_vector_at p' F' A' j hp hj).eqTrans
    ((rem_eq_of_scale_one_eq p' F' A' B' j h hj).eqTrans
      (pack_residue_vector_at p' F' B' j hp hj).eqSymm)

omit [ModularCoefficients] in
private theorem decode_packed_vector_scale (p F V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] residueWordVector p F (packResidueVector p F V) ≐ coeffScale p F one V := by
  have hd := decode_packed_vector p F V hp
  change Γ ⊢[PRAAx] residueWordVector p F (packResidueVector p F V) ≐ scalarVector p F one V at hd
  rw [← CoordinateCoefficients.coordinate_scale] at hd
  exact hd

/-- `packResidueVector p F A = 0` if and only if `coeffScale p F one A = coeffZero p F`. -/
theorem pack_residue_eq_zero_iff (p F A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      (packResidueVector p F A ≐ zero ⟶ coeffScale p F one A ≐ coeffZero p F) ⋏
      (coeffScale p F one A ≐ coeffZero p F ⟶ packResidueVector p F A ≐ zero) := by
  have h0_lt : Γ ⊢[PRAAx] lt zero (pw p F) := pw_one_le hp F
  have hpack0 : Γ ⊢[PRAAx] packResidueVector p F (coeffZero p F) ≐ zero := by
    refine word_eq_of_digits p F _ zero hp (pack_residue_vector_lt p F _ hp) h0_lt ?_
    ipra_enter [hj] with [hp] using [digit, subst_packResidueVector, subst_coeffZero, rem, quo, pw]
    ipra_scope j sh Δ shifting [p, F]
    have hze : Δ ⊢[PRAAx] entry (coeffZero p' F') j ≐ zero := by
      have hz := entry_congr (coeff_scale_zero p' F' (coeffZero p' F') hp).eqSymm (.eqRefl j)
      have hsc := scalar_vector_at (Γ := Δ) p' F' zero (coeffZero p' F') j hj
      rw [← CoordinateCoefficients.coordinate_scale] at hsc
      exact hz.eqTrans (hsc.eqTrans
        ((congrAp2 remF (zero_mul _) (.eqRefl p')).eqTrans (rem_zero p')))
    have hq0 : Δ ⊢[PRAAx] quo zero (pw p' j) ≐ zero :=
      (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_one_le hp) j) (pw_one_le hp j)).andE₁
    exact (pack_residue_vector_at p' F' (coeffZero p' F') j hp hj).eqTrans
      ((congrAp2 remF hze (.eqRefl p')).eqTrans (congrAp2 remF hq0 (.eqRefl p')).eqSymm)
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ₁ : List (Fm PTm n) := (packResidueVector p F A ≐ zero) :: Γ
    have heq : Δ₁ ⊢[PRAAx] packResidueVector p F A ≐ packResidueVector p F (coeffZero p F) :=
      Prf.hyp0.eqTrans hpack0.wk.eqSymm
    have hdecA : Δ₁ ⊢[PRAAx] residueWordVector p F (packResidueVector p F A) ≐ coeffScale p F one A :=
      decode_packed_vector_scale p F A hp.wk
    have hdec0 : Δ₁ ⊢[PRAAx] residueWordVector p F (packResidueVector p F (coeffZero p F)) ≐
        coeffZero p F :=
      (decode_packed_vector_scale p F (coeffZero p F) hp.wk).eqTrans (scalar_zero_vec p F one)
    have hcongr : Δ₁ ⊢[PRAAx] residueWordVector p F (packResidueVector p F A) ≐
        residueWordVector p F (packResidueVector p F (coeffZero p F)) := by
      ipra_rw [heq] using [residueWordVector, subst_digitRows]
    exact hdecA.eqSymm.eqTrans (hcongr.eqTrans hdec0)
  · let Δ₂ : List (Fm PTm n) := (coeffScale p F one A ≐ coeffZero p F) :: Γ
    have hsc : Δ₂ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one (coeffZero p F) :=
      Prf.hyp0.eqTrans (scalar_zero_vec p F one).eqSymm
    exact (pack_residue_congr_scale_one p F A (coeffZero p F) hp.wk hsc).eqTrans hpack0.wk

omit [ModularCoefficients] in
private theorem scale_p_of_scale_q (p q F c A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] coeffScale p F one (coeffScale q F c A) ≐ coeffScale p F c A := by
  simp only [CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries F _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hi] with [hp, hq, hd] using [subst_scalarVector, subst_entry]
  ipra_scope i sh Δ shifting [p, q, F, c, A]
  have hp_pos := Common.pos_of_one_le hp
  have hq_pos := Common.pos_of_one_le hq
  refine (scalar_vector_at p' F' one (scalarVector q' F' c' A') i hi).eqTrans ?_
  refine (congrAp2 remF ((one_mul _).eqTrans (scalar_vector_at q' F' c' A' i hi)) (.eqRefl p')).eqTrans ?_
  exact (remdvd hp_pos hq_pos hd).eqTrans (scalar_vector_at p' F' c' A' i hi).eqSymm

omit [ModularCoefficients] in
private theorem scale_p_of_add_q (p q F A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] coeffScale p F one (coeffAdd q F A B) ≐
      coeffAdd p F (coeffScale p F one A) (coeffScale p F one B) := by
  simp only [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_add]
  refine packed_vectors_eq_of_entries F _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hi] with [hp, hq, hd] using [subst_scalarVector, subst_sumVector, subst_entry]
  ipra_scope i sh Δ shifting [p, q, F, A, B]
  have hp_pos := Common.pos_of_one_le hp
  have hq_pos := Common.pos_of_one_le hq
  have hl : Δ ⊢[PRAAx] entry (scalarVector p' F' one (sumVector q' F' A' B')) i ≐
      rem (entry A' i + entry B' i) p' :=
    (scalar_vector_at p' F' one (sumVector q' F' A' B') i hi).eqTrans
      ((congrAp2 remF ((one_mul _).eqTrans (sum_vector_at q' F' A' B' i hi)) (.eqRefl p')).eqTrans
        (remdvd hp_pos hq_pos hd))
  have hrA : Δ ⊢[PRAAx] rem (entry (scalarVector p' F' one A') i) p' ≐ rem (entry A' i) p' :=
    (congrAp2 remF (scalar_vector_at p' F' one A' i hi) (.eqRefl p')).eqTrans
      ((Division.rem_idempotent hp_pos).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p')))
  have hrB : Δ ⊢[PRAAx] rem (entry (scalarVector p' F' one B') i) p' ≐ rem (entry B' i) p' :=
    (congrAp2 remF (scalar_vector_at p' F' one B' i hi) (.eqRefl p')).eqTrans
      ((Division.rem_idempotent hp_pos).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p')))
  have hr : Δ ⊢[PRAAx] entry (sumVector p' F' (scalarVector p' F' one A') (scalarVector p' F' one B')) i ≐
      rem (entry A' i + entry B' i) p' :=
    (sum_vector_at p' F' _ _ i hi).eqTrans (rem_add_congr hp_pos hrA hrB)
  exact hl.eqTrans hr.eqSymm

private theorem scale_p_eq_of_sub_q_zero (p q F A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (h : Γ ⊢[PRAAx] coeffScale p F one (coeffSub q F A B) ≐ coeffZero p F) :
    Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B := by
  have hadd := scale_p_of_add_q p q F A (coeffNeg q F B) hp hq hd
  have hneg : Γ ⊢[PRAAx] coeffScale p F one (coeffNeg q F B) ≐ coeffNeg p F (coeffScale p F one B) := by
    refine (scale_p_of_scale_q p q F (pred q) B hp hq hd).eqTrans ?_
    refine (coeff_scale_rem p F (pred q) B hp).eqTrans ?_
    refine (scale_scalar_congr p F B (pred_rem_of_dvd p q hp hq hd)).eqTrans ?_
    exact ((scale_mul p F (pred p) one B hp).eqTrans
      (scale_scalar_congr p F B (Common.mul_one_right (pred p)))).eqSymm
  have hsub_p : Γ ⊢[PRAAx] coeffSub p F (coeffScale p F one A) (coeffScale p F one B) ≐ coeffZero p F :=
    (sum_congr p F (.eqRefl _) hneg).eqSymm.eqTrans (hadd.eqSymm.eqTrans h)
  exact coeff_eq_of_sub_zero_of_red p F _ _ hp
    (coeff_scale_one_scale p F one A hp) (coeff_scale_one_scale p F one B hp) hsub_p

/-- Modulo `p` (`p ∣ q`), `packedEval q F r s X F` depends only on the mod-`p` reduction of its
coefficient vector. -/
theorem packed_eval_mod_p_congr (p q F r s X A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (h : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] coeffScale p F one (packedEval q F r s X F A) ≐
      coeffScale p F one (packedEval q F r s X F B) := by
  let D := coeffSub q F A B
  have hD_red : Γ ⊢[PRAAx] coeffScale q F one D ≐ D := coeff_add_reduced_any q F A (coeffNeg q F B) hq
  have hD_p : Γ ⊢[PRAAx] coeffScale p F one D ≐ coeffZero p F :=
    scale_p_sub_zero_of_scale_p_eq p q F A B hp hq hd h
  have hmult : Γ ⊢[PRAAx] coeffScale q F p (quotientVector p F D) ≐ D :=
    vector_multiple_of_residue_zero p q F D hp hq hd hD_red hD_p
  have hev_sub : Γ ⊢[PRAAx] coeffSub q F (packedEval q F r s X F A) (packedEval q F r s X F B) ≐
      coeffScale q F p (packedEval q F r s X F (quotientVector p F D)) :=
    (packed_eval_sub_vec q F r s X A B hq).eqSymm.eqTrans
      ((monic_eval_congr q F r s X F hmult.eqSymm).eqTrans
        (packed_eval_scale_vec q F r s X p (quotientVector p F D) hq))
  have hp_zero : Γ ⊢[PRAAx] coeffScale p F one
      (coeffScale q F p (packedEval q F r s X F (quotientVector p F D))) ≐ coeffZero p F :=
    (scale_p_of_scale_q p q F p _ hp hq hd).eqTrans
      (ModularCoefficients.coeff_scale_dvd p F p _ hp (dvd_self' (Common.pos_of_one_le hp)))
  exact scale_p_eq_of_sub_q_zero p q F _ _ hp hq hd
    ((scalar_right_congr p F one hev_sub).eqTrans hp_zero)

def modPCongruentRow (Ψ₀ : PTm 2) (p F z₀ A : PTm n) : Fm PTm n :=
  Fm.all
    (coeffScale (Syn.shift p) (Syn.shift F) one (Syn.shift A) ≐
       coeffScale (Syn.shift p) (Syn.shift F) one (var 0) ⟶
     coeffScale (Syn.shift p) (Syn.shift F) one (inst2 Ψ₀ (Syn.shift A) (Syn.shift z₀)) ≐
       coeffScale (Syn.shift p) (Syn.shift F) one (inst2 Ψ₀ (var 0) (Syn.shift z₀)))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modPCongruentRow [subst_coeffScale, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- `Ψ₀(·, z₀)` respects mod-`p` congruence of vectors of width `F`. -/
def modPCongruent (Ψ₀ : PTm 2) (p F z₀ : PTm n) : Fm PTm n :=
  Fm.all (modPCongruentRow Ψ₀ (Syn.shift p) (Syn.shift F) (Syn.shift z₀) (var 0))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modPCongruent [subst_modPCongruentRow, Syn.subst_shift, Syn.shift_subst]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem mod_p_congruent_at (Ψ₀ : PTm 2) (p F z₀ A B : PTm n)
    (h : Γ ⊢[PRAAx] modPCongruent Ψ₀ p F z₀)
    (hAB : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] coeffScale p F one (inst2 Ψ₀ A z₀) ≐ coeffScale p F one (inst2 Ψ₀ B z₀) := by
  have row : Γ ⊢[PRAAx] modPCongruentRow Ψ₀ p F z₀ A := by
    simpa only [modPCongruent, subst_modPCongruentRow, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE A
  have col : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B ⟶
      coeffScale p F one (inst2 Ψ₀ A z₀) ≐ coeffScale p F one (inst2 Ψ₀ B z₀) := by
    simpa only [modPCongruentRow, Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_inst2,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using row.allE B
  exact col.impE hAB

private def modCodeParam (p q F r s X z₀ : PTm n) : PTm n :=
  pairT (pairT (pairT p q) (pairT F r)) (pairT (pairT s X) z₀)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modCodeParam

private def psiCodeBody (Ψ₀ : PTm 2) : PTm 2 :=
  let c := var 0
  let d := var 1
  let pq := fstT (fstT d)
  let Fr := sndT (fstT d)
  let p := fstT pq
  let q := sndT pq
  let F := fstT Fr
  let z₀ := sndT (sndT d)
  packResidueVector p F (inst2 Ψ₀ (coeffScale q F one (residueWordVector p F c)) z₀)

private def evalCodeBody : PTm 2 :=
  let c := var 0
  let d := var 1
  let pq := fstT (fstT d)
  let Fr := sndT (fstT d)
  let sX := fstT (sndT d)
  let p := fstT pq
  let q := sndT pq
  let F := fstT Fr
  let r := sndT Fr
  let s := fstT sX
  let X := sndT sX
  packResidueVector p F (packedEval q F r s X F (coeffScale q F one (residueWordVector p F c)))

omit [ModularCoefficients] [CoordinateCoefficients] in
private theorem inst2_psiCodeBody (Ψ₀ : PTm 2) (p q F r s X z₀ c : PTm n) :
    Γ ⊢[PRAAx] inst2 (psiCodeBody Ψ₀) c (modCodeParam p q F r s X z₀) ≐
      packResidueVector p F (inst2 Ψ₀ (coeffScale q F one (residueWordVector p F c)) z₀) := by
  let d := modCodeParam p q F r s X z₀
  have hfst : Γ ⊢[PRAAx] fstT d ≐ pairT (pairT p q) (pairT F r) := fst_pair _ _
  have hsnd : Γ ⊢[PRAAx] sndT d ≐ pairT (pairT s X) z₀ := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT d)) ≐ p :=
    (congrFst (congrFst hfst)).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair p q))
  have hq : Γ ⊢[PRAAx] sndT (fstT (fstT d)) ≐ q :=
    (congrSnd (congrFst hfst)).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair p q))
  have hF : Γ ⊢[PRAAx] fstT (sndT (fstT d)) ≐ F :=
    (congrFst (congrSnd hfst)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair F r))
  have hz : Γ ⊢[PRAAx] sndT (sndT d) ≐ z₀ := (congrSnd hsnd).eqTrans (snd_pair _ z₀)
  unfold psiCodeBody
  rw [inst2]
  simp only [subst_packResidueVector, subst_inst2, subst_coeffScale,
    residueWordVector, subst_digitRows, subst_fstT, subst_sndT, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (packResidueVector (var 0) (var 1)
      (inst2 Ψ₀ (coeffScale (var 2) (var 1) one (residueWordVector (var 0) (var 1) (var 4))) (var 3)) : PTm 5)
    with [hp, hF, hq, hz, .eqRefl c]
    using [subst_packResidueVector, subst_inst2, subst_coeffScale, residueWordVector, subst_digitRows]

omit [ModularCoefficients] [CoordinateCoefficients] in
private theorem inst2_evalCodeBody (p q F r s X z₀ c : PTm n) :
    Γ ⊢[PRAAx] inst2 evalCodeBody c (modCodeParam p q F r s X z₀) ≐
      packResidueVector p F (packedEval q F r s X F (coeffScale q F one (residueWordVector p F c))) := by
  ipra_eval [evalCodeBody, modCodeParam, subst_packResidueVector, subst_packedEval, subst_coeffScale,
    residueWordVector, subst_digitRows]

omit [ModularCoefficients] in
private theorem scale_p_repack_code (p q F V : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] coeffScale p F one (coeffScale q F one (residueWordVector p F (packResidueVector p F V))) ≐
      coeffScale p F one V :=
  (scale_p_of_scale_q p q F one _ hp hq hd).eqTrans
    ((scalar_right_congr p F one (decode_packed_vector_scale p F V hp)).eqTrans
      (coeff_scale_one_scale p F one V hp))

/-- **Finite-Range Right-to-Left Mod-`p` Inverse Theorem**:
For `p ∣ q` (`1 ≤ p`, `1 ≤ q`) and any mod-`p`-congruent map `Ψ₀(·, z₀)`, if `Ψ₀` is a mod-`p`
right inverse to `packedEval q F r s X F` (`modPRightInv`), then `Ψ₀` is automatically a mod-`p`
left inverse (`modPLeftInv`). -/
theorem mod_p_left_inv_of_right_inv (Ψ₀ : PTm 2) (p q F r s X z₀ : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hcongr : Γ ⊢[PRAAx] modPCongruent Ψ₀ p F z₀)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    Γ ⊢[PRAAx] modPLeftInv Ψ₀ p q F r s X z₀ := by
  let par := modCodeParam p q F r s X z₀
  let f := psiCodeBody Ψ₀
  let g := evalCodeBody
  have hrange_f : Γ ⊢[PRAAx] boundedRange f (pw p F) par := by
    unfold boundedRange boundedInto
    ipra_enter [_hc] with [hp] using [subst_inst2, subst_modCodeParam, pw]
    ipra_scope c sh Δ shifting [p, q, F, r, s, X, z₀]
    have hout := lt_congr (inst2_psiCodeBody (Γ := Δ) Ψ₀ p' q' F' r' s' X' z₀' c).eqSymm (.eqRefl _)
      (pack_residue_vector_lt p' F' _ hp)
    simpa only [c, p', q', F', r', s', X', z₀', par, Syn.shift, subst_modCodeParam] using hout
  have hleft_fg : Γ ⊢[PRAAx] boundedLeftInv f g (pw p F) par par := by
    unfold boundedLeftInv
    ipra_enter [hc] with [hp, hq, hd, hright] using
      [subst_inst2, subst_modCodeParam, subst_modPRightInv, pw]
    ipra_scope c sh Δ shifting [p, q, F, r, s, X, z₀]
    let par' := modCodeParam p' q' F' r' s' X' z₀'
    let Rc := coeffScale q' F' one (residueWordVector p' F' c)
    let Wc := inst2 Ψ₀ Rc z₀'
    let u := packResidueVector p' F' Wc
    have hfc : Δ ⊢[PRAAx] inst2 f c par' ≐ u := inst2_psiCodeBody Ψ₀ p' q' F' r' s' X' z₀' c
    have hgfc : Δ ⊢[PRAAx] inst2 g (inst2 f c par') par' ≐
        packResidueVector p' F' (packedEval q' F' r' s' X' F' (coeffScale q' F' one (residueWordVector p' F' u))) :=
      (congrInst2 g hfc (.eqRefl par')).eqTrans (inst2_evalCodeBody p' q' F' r' s' X' z₀' u)
    have hUu_modp : Δ ⊢[PRAAx] coeffScale p' F' one (coeffScale q' F' one (residueWordVector p' F' u)) ≐
        coeffScale p' F' one Wc :=
      scale_p_repack_code p' q' F' Wc hp hq hd
    have hev_congr : Δ ⊢[PRAAx]
        coeffScale p' F' one (packedEval q' F' r' s' X' F' (coeffScale q' F' one (residueWordVector p' F' u))) ≐
        coeffScale p' F' one (packedEval q' F' r' s' X' F' Wc) :=
      packed_eval_mod_p_congr p' q' F' r' s' X' _ Wc hp hq hd hUu_modp
    have hr_at := hright.allE Rc
    simp only [Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_packedEval, subst_inst2,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hr_at
    have hr_Rc : Δ ⊢[PRAAx] coeffScale p' F' one (packedEval q' F' r' s' X' F' Wc) ≐
        coeffScale p' F' one (residueWordVector p' F' c) :=
      (hr_at.impE (coeff_scale_one_scale q' F' one _ hq)).eqTrans
        (scale_p_of_scale_q p' q' F' one _ hp hq hd)
    have hout := hgfc.eqTrans
      ((pack_residue_congr_scale_one p' F' _ _ hp (hev_congr.eqTrans hr_Rc)).eqTrans
        (pack_residue_word_vector p' F' c hp hc))
    simpa only [c, p', q', F', r', s', X', z₀', par, par', Syn.shift, subst_modCodeParam] using hout
  have hright_gf : Γ ⊢[PRAAx] boundedLeftInv g f (pw p F) par par :=
    (bounded_right_of_left_inv f g (pw p F) par par hrange_f hleft_fg).andE₂
  dsimp only [par] at hright_gf
  unfold modPLeftInv
  ipra_enter [_hV] with [hp, hq, hd, hcongr, hright_gf] using
    [subst_coeffScale, subst_packedEval, subst_inst2, subst_modPCongruent,
     subst_boundedLeftInv, subst_modCodeParam, pw]
  ipra_scope V sh Δ shifting [p, q, F, r, s, X, z₀]
  let par' := modCodeParam p' q' F' r' s' X' z₀'
  let u := packResidueVector p' F' V
  have hu_lt : Δ ⊢[PRAAx] lt u (pw p' F') := pack_residue_vector_lt p' F' V hp
  have hgf_u : Δ ⊢[PRAAx] inst2 f (inst2 g u par') par' ≐ u :=
    bounded_left_inv_at g f (pw p' F') par' par' u hright_gf hu_lt
  have hUu_modp : Δ ⊢[PRAAx] coeffScale p' F' one (coeffScale q' F' one (residueWordVector p' F' u)) ≐
      coeffScale p' F' one V :=
    scale_p_repack_code p' q' F' V hp hq hd
  have hev_u : Δ ⊢[PRAAx]
      coeffScale p' F' one (packedEval q' F' r' s' X' F' (coeffScale q' F' one (residueWordVector p' F' u))) ≐
      coeffScale p' F' one (packedEval q' F' r' s' X' F' V) :=
    packed_eval_mod_p_congr p' q' F' r' s' X' _ V hp hq hd hUu_modp
  let w := packResidueVector p' F' (packedEval q' F' r' s' X' F' V)
  have hgu_eq_w : Δ ⊢[PRAAx] inst2 g u par' ≐ w :=
    (inst2_evalCodeBody p' q' F' r' s' X' z₀' u).eqTrans
      (pack_residue_congr_scale_one p' F' _ _ hp hev_u)
  have hfw_eq_u : Δ ⊢[PRAAx]
      packResidueVector p' F' (inst2 Ψ₀ (coeffScale q' F' one (residueWordVector p' F' w)) z₀') ≐ u :=
    (inst2_psiCodeBody Ψ₀ p' q' F' r' s' X' z₀' w).eqSymm.eqTrans
      ((congrInst2 f hgu_eq_w.eqSymm (.eqRefl par')).eqTrans hgf_u)
  have hRw_modp : Δ ⊢[PRAAx] coeffScale p' F' one (coeffScale q' F' one (residueWordVector p' F' w)) ≐
      coeffScale p' F' one (packedEval q' F' r' s' X' F' V) :=
    scale_p_repack_code p' q' F' (packedEval q' F' r' s' X' F' V) hp hq hd
  have hpsi_congr : Δ ⊢[PRAAx]
      coeffScale p' F' one (inst2 Ψ₀ (packedEval q' F' r' s' X' F' V) z₀') ≐
      coeffScale p' F' one (inst2 Ψ₀ (coeffScale q' F' one (residueWordVector p' F' w)) z₀') :=
    mod_p_congruent_at Ψ₀ p' F' z₀' _ _ hcongr hRw_modp.eqSymm
  have hdec_lhs : Δ ⊢[PRAAx]
      residueWordVector p' F'
        (packResidueVector p' F' (inst2 Ψ₀ (coeffScale q' F' one (residueWordVector p' F' w)) z₀')) ≐
      coeffScale p' F' one (inst2 Ψ₀ (coeffScale q' F' one (residueWordVector p' F' w)) z₀') :=
    decode_packed_vector_scale p' F' _ hp
  have hdec_rhs : Δ ⊢[PRAAx] residueWordVector p' F' u ≐ coeffScale p' F' one V :=
    decode_packed_vector_scale p' F' V hp
  have hdec_eq : Δ ⊢[PRAAx]
      residueWordVector p' F'
        (packResidueVector p' F' (inst2 Ψ₀ (coeffScale q' F' one (residueWordVector p' F' w)) z₀')) ≐
      residueWordVector p' F' u := by
    ipra_rw [hfw_eq_u] using [residueWordVector, subst_digitRows]
  exact hpsi_congr.eqTrans (hdec_lhs.eqSymm.eqTrans (hdec_eq.eqTrans hdec_rhs))

end WithCoords

end ModPRightToLeftInverse

/-! ## Section 2: Automatic Degree-`F` Monic Relation & Power-Basis Matrix Certificate -/

section PowerBasisMatrixCertificate

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Automatic degree-`F` monic relation code `R_alt` for `X_to` modulo `q`, obtained by lifting
`X_to^F` via `padicLift`. -/
def powerBasisRelation (Ψ₀ : PTm 2) (p q F R_tower S_tower X_to z₀ k : PTm n) : PTm n :=
  generatorRelation q F
    (padicLift Ψ₀ p q F R_tower S_tower X_to z₀ k (coeffPower q F R_tower S_tower X_to F))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst powerBasisRelation [subst_generatorRelation, subst_padicLift, subst_coeffPower]

/-- `powerBasisRelation` automatically satisfies `R_alt < q^F` and the degree-`F` root equation
`packedEval ... (basis^F) = X_to^F`. -/
theorem power_basis_relation_spec (Ψ₀ : PTm 2) (p q F S_alt R_tower S_tower X_to z₀ k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hF : Γ ⊢[PRAAx] le two F) (hR_to : Γ ⊢[PRAAx] lt R_tower (pw q F))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F R_tower S_tower X_to z₀) :
    let R_alt := powerBasisRelation Ψ₀ p q F R_tower S_tower X_to z₀ k
    Γ ⊢[PRAAx]
      lt R_alt (pw q F) ⋏
      coeffPower q F R_alt S_alt (basis q F one) F ≐
        padicLift Ψ₀ p q F R_tower S_tower X_to z₀ k (coeffPower q F R_tower S_tower X_to F) ⋏
      packedEval q F R_tower S_tower X_to F (coeffPower q F R_alt S_alt (basis q F one) F) ≐
        coeffPower q F R_tower S_tower X_to F := by
  intro R_alt
  have posq := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  let XF := coeffPower q F R_tower S_tower X_to F
  let C := padicLift Ψ₀ p q F R_tower S_tower X_to z₀ k XF
  have hlt : Γ ⊢[PRAAx] lt R_alt (pw q F) := generator_relation_lt q F C posq
  have hlift := padic_lift_spec Ψ₀ p q F R_tower S_tower X_to z₀ k XF hp posq hd hpk hright
  have hgv : Γ ⊢[PRAAx] coeffPower q F R_alt S_alt (basis q F one) F ≐ C :=
    (generator_vector q F S_alt C hq hF).eqTrans hlift.andE₁
  have hroot : Γ ⊢[PRAAx] packedEval q F R_tower S_tower X_to F
      (coeffPower q F R_alt S_alt (basis q F one) F) ≐ XF :=
    (monic_eval_congr q F R_tower S_tower X_to F hgv).eqTrans
      (hlift.andE₂.eqTrans (one_fixes_power q F R_tower S_tower X_to F hq hF1 hR_to))
  exact .andI hlt (.andI hgv hroot)

/-- Full automatic two-sided monic presentation isomorphism `(p^k, F, R_alt, S_alt) ↔
(p^k, F, R_tower, S_tower)` from a mod-`p`-congruent right inverse `Ψ₀` preserving zero:
derives `modPLeftInv`, `R_alt < q^F`, `root`, generator decoding `Φ(basis) = 1 • X_to`, and
all-power decoding `∀ j, Φ(basis^j) = X_to^j`. -/
theorem tower_auto_monic_presentation_iso (Ψ₀ : PTm 2)
    (p k F S_alt R_tower S_tower X_to z₀ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p k) F))
    (hcongr : Γ ⊢[PRAAx] modPCongruent Ψ₀ p F z₀)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p (pw p k) F R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀) :
    let q := pw p k
    let R_alt := powerBasisRelation Ψ₀ p q F R_tower S_tower X_to z₀ k
    let fwdData := packedEvalData q F R_tower S_tower X_to F
    let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ k
    Γ ⊢[PRAAx]
      lt R_alt (pw q F) ⋏
      coeffHom packedEvalBody q F R_alt S_alt q F R_tower S_tower fwdData ⋏
      coeffHom (padicLiftBody Ψ₀) q F R_tower S_tower q F R_alt S_alt bwdData ⋏
      Fm.all (inst2 packedEvalBody (inst2 (padicLiftBody Ψ₀) (var 0) (Syn.shift bwdData))
        (Syn.shift fwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) ⋏
      Fm.all (inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody (var 0) (Syn.shift fwdData))
        (Syn.shift bwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) ⋏
      inst2 packedEvalBody (basis q F one) fwdData ≐ coeffScale q F one X_to ⋏
      inst2 (padicLiftBody Ψ₀) X_to bwdData ≐ basis q F one ⋏
      Fm.all (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower)
        (Syn.shift X_to) (Syn.shift F)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_alt) (Syn.shift S_alt)
          (basis (Syn.shift q) (Syn.shift F) one) (var 0)) ≐
        coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower)
          (Syn.shift X_to) (var 0)) := by
  intro q R_alt fwdData bwdData
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hF1 := le_trans Common.one_le_two hF
  have hleft := mod_p_left_inv_of_right_inv Ψ₀ p q F R_tower S_tower X_to z₀ posp posq hd hcongr hright
  have hrel := power_basis_relation_spec Ψ₀ p q F S_alt R_tower S_tower X_to z₀ k
    posp hq hd hdvd hF hr hright
  have hiso := monic_presentation_iso Ψ₀ p q F R_alt S_alt R_tower S_tower X_to z₀ k
    hp hk hq hd hdvd hdvd hF hrel.andE₁ hr hrel.andE₂.andE₂ hright hleft hzero
  have hfwd := hiso.andE₁
  have hX1 : Γ ⊢[PRAAx] coeffPower q F R_tower S_tower X_to one ≐ coeffScale q F one X_to :=
    (coeff_power_succ q F R_tower S_tower X_to zero).eqTrans
      ((mul_pair_congr q F R_tower S_tower (coeff_power_zero q F R_tower S_tower X_to) (.eqRefl X_to)).eqTrans
        (monic_unit_action q F R_tower S_tower X_to hq hF1 hr))
  have hgen_fwd : Γ ⊢[PRAAx] inst2 packedEvalBody (basis q F one) fwdData ≐ coeffScale q F one X_to :=
    (monic_eval_at q F R_tower S_tower X_to F (basis q F one)).eqTrans
      ((monic_eval_basis q F R_tower S_tower X_to F one hq hF1 hr hF).eqTrans hX1)
  have hbas_red : Γ ⊢[PRAAx] coeffScale q F one (basis q F one) ≐ basis q F one :=
    generator_reduced q F R_alt S_alt hq hF hrel.andE₁
  have hl_bas := hiso.andE₂.andE₂.andE₂.allE (basis q F one)
  simp only [Fm.subst_eq, subst_inst2, subst_coeffScale, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hl_bas
  have hbwd_scale : Γ ⊢[PRAAx]
      inst2 (padicLiftBody Ψ₀) (coeffScale q F one X_to) bwdData ≐
      inst2 (padicLiftBody Ψ₀) X_to bwdData :=
    (coeff_map_scale_of_hom (padicLiftBody Ψ₀) q F R_tower S_tower q F R_alt S_alt bwdData one X_to
      hq hF1 hr hq hF1 hrel.andE₁ hiso.andE₂.andE₁).eqTrans
      ((inst2_padicLiftBody Ψ₀ p q F R_tower S_tower X_to z₀ k X_to |> scalar_right_congr q F one).eqTrans
        ((padic_lift_spec Ψ₀ p q F R_tower S_tower X_to z₀ k X_to posp posq hd hdvd hright).andE₁.eqTrans
          (inst2_padicLiftBody Ψ₀ p q F R_tower S_tower X_to z₀ k X_to).eqSymm))
  have hgen_bwd : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) X_to bwdData ≐ basis q F one :=
    hbwd_scale.eqSymm.eqTrans
      ((congrInst2 (padicLiftBody Ψ₀) hgen_fwd.eqSymm (.eqRefl bwdData)).eqTrans
        (hl_bas.eqTrans hbas_red))
  have hpow_all : Γ ⊢[PRAAx] Fm.all
      (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower)
        (Syn.shift X_to) (Syn.shift F)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_alt) (Syn.shift S_alt)
          (basis (Syn.shift q) (Syn.shift F) one) (var 0)) ≐
        coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower)
          (Syn.shift X_to) (var 0)) := by
    dsimp only [q, R_alt, fwdData] at hq hr hfwd hgen_fwd ⊢
    ipra_enter with [hq, hF1, hr, hfwd, hgen_fwd] using
      [subst_packedEval, subst_coeffPower, subst_basis, subst_coeffHom, subst_packedEvalData,
       subst_powerBasisRelation, subst_inst2, subst_coeffScale, pw]
    let j : PTm (n + 1) := var 0
    let p' := Syn.shift p
    let k' := Syn.shift k
    let q' := pw p' k'
    let F' := Syn.shift F
    let R_tower' := Syn.shift R_tower
    let S_tower' := Syn.shift S_tower
    let X_to' := Syn.shift X_to
    let z₀' := Syn.shift z₀
    let S_alt' := Syn.shift S_alt
    let R_alt' := powerBasisRelation Ψ₀ p' q' F' R_tower' S_tower' X_to' z₀' k'
    let fdat := packedEvalData q' F' R_tower' S_tower' X_to' F'
    have hout := (monic_eval_at (Γ := Γ.map Fm.shift) q' F' R_tower' S_tower' X_to' F' _).eqSymm.eqTrans
      ((coeff_map_power packedEvalBody q' F' R_alt' S_alt' q' F' R_tower' S_tower' fdat
        (basis q' F' one) j hfwd).eqTrans
        ((coeff_power_congr q' F' R_tower' S_tower' hgen_fwd (.eqRefl j)).eqTrans
          (coeff_power_normalize q' F' R_tower' S_tower' X_to' j hq hF1 hr)))
    simpa only [j, p', k', q', F', R_tower', S_tower', X_to', z₀', S_alt', R_alt', fdat,
      Syn.shift, subst_powerBasisRelation, pw] using hout
  exact .andI hrel.andE₁ (.andI hfwd (.andI hiso.andE₂.andE₁
    (.andI hiso.andE₂.andE₂.andE₁ (.andI hiso.andE₂.andE₂.andE₂
      (.andI hgen_fwd (.andI hgen_bwd hpow_all))))))

def powerBasisColBody : PTm 2 :=
  let d := var 1
  let qF := fstT d
  let rsX := sndT d
  let rs := fstT rsX
  coeffPower (fstT qF) (sndT qF) (fstT rs) (sndT rs) (sndT rsX) (var 0)

/-- Column table `[1, X, X^2, ..., X^(F-1)]` of the power basis of `X` in `(q, F, r, s)`. -/
def powerBasisMatrix (q F r s X : PTm n) : PTm n :=
  sequence powerBasisColBody F (pairT (pairT q F) (pairT (pairT r s) X))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst powerBasisMatrix [subst_sequence]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Column `j < F` of `powerBasisMatrix q F r s X` is `coeffPower q F r s X j`. -/
theorem power_basis_matrix_at (q F r s X j : PTm n) (hj : Γ ⊢[PRAAx] lt j F) :
    Γ ⊢[PRAAx] entry (powerBasisMatrix q F r s X) j ≐ coeffPower q F r s X j := by
  refine (sequence_decode powerBasisColBody hj).eqTrans ?_
  ipra_eval [powerBasisColBody, subst_coeffPower]

def modMatVecTerm : PTm 2 :=
  let d := var 1
  let pF := fstT d
  let MV := sndT d
  coeffScale (fstT pF) (sndT pF) (entry (sndT MV) (var 0)) (entry (fstT MV) (var 0))

/-- Mod-`p` matrix-vector product `M · V = ∑_{k < F} (entry V k) •_p (entry M k)` for an `F`-column
table `M`. -/
def modMatVec (p F M V : PTm n) : PTm n :=
  coeffSum modMatVecTerm p F F (pairT (pairT p F) (pairT M V))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst modMatVec [subst_coeffSum]

/-- Packed parameter `(p, F, M)` for `modMatVecBody`. -/
def modMatVecData (p F M : PTm n) : PTm n := pairT (pairT p F) M
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst modMatVecData

/-- `PTm 2` body `(V, ⟨⟨p, F⟩, M⟩) ↦ modMatVec p F M V`. -/
def modMatVecBody : PTm 2 :=
  let d := var 1
  modMatVec (fstT (fstT d)) (sndT (fstT d)) (sndT d) (var 0)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem inst2_modMatVecBody (p F M V : PTm n) :
    Γ ⊢[PRAAx] inst2 modMatVecBody V (modMatVecData p F M) ≐ modMatVec p F M V := by
  ipra_eval [modMatVecBody, modMatVecData, subst_modMatVec]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod_mat_vec_term_at (p F M V k : PTm n) :
    Γ ⊢[PRAAx] inst2 modMatVecTerm k (pairT (pairT p F) (pairT M V)) ≐
      coeffScale p F (entry V k) (entry M k) := by
  ipra_eval [modMatVecTerm, subst_coeffScale, subst_entry]

omit [MonicCoefficients] in
private theorem mod_mat_vec_congr_scale_one (p F M A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hAB : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] modMatVec p F M A ≐ modMatVec p F M B := by
  refine fold_congr modMatVecTerm modMatVecTerm p F F _ _ ?_
  ipra_enter [hk] with [hp, hAB] using [subst_pairT, subst_coeffScale]
  ipra_scope k sh Δ shifting [p, F, M, A, B]
  have hrem := rem_eq_of_scale_one_eq p' F' A' B' k hAB hk
  exact (mod_mat_vec_term_at p' F' M' A' k).eqTrans
    ((coeff_scale_rem p' F' (entry A' k) (entry M' k) hp).eqTrans
      ((scale_scalar_congr p' F' (entry M' k) hrem).eqTrans
        ((coeff_scale_rem p' F' (entry B' k) (entry M' k) hp).eqSymm.eqTrans
          (mod_mat_vec_term_at p' F' M' B' k).eqSymm)))

omit [MonicCoefficients] in
/-- `modMatVecBody` respects mod-`p` congruence (`modPCongruent`). -/
theorem mod_mat_vec_congruent (p F M : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] modPCongruent modMatVecBody p F (modMatVecData p F M) := by
  unfold modPCongruent modPCongruentRow
  ipra_enter with [hp] using [subst_coeffScale, subst_inst2, subst_modMatVecData]
  ipra_enter [hAB] with [hp] using [subst_coeffScale, subst_inst2, subst_modMatVecData]
  let B : PTm (n + 2) := var 0
  let A : PTm (n + 2) := var 1
  let p'' := Syn.shift (Syn.shift p)
  let F'' := Syn.shift (Syn.shift F)
  let M'' := Syn.shift (Syn.shift M)
  have heq := mod_mat_vec_congr_scale_one p'' F'' M'' A B hp hAB
  have hout := scalar_right_congr p'' F'' one
    ((inst2_modMatVecBody p'' F'' M'' A).eqTrans
      (heq.eqTrans (inst2_modMatVecBody p'' F'' M'' B).eqSymm))
  simpa only [A, B, p'', F'', M'', Syn.shift, subst_modMatVecData] using hout

omit [MonicCoefficients] in
private theorem mod_mat_vec_zero_of_scale_zero (p F M V : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] coeffScale p F one V ≐ coeffZero p F) :
    Γ ⊢[PRAAx] modMatVec p F M V ≐ coeffZero p F := by
  refine fold_zero modMatVecTerm p F F _ ?_
  ipra_enter [hk] with [hp, hz] using [subst_pairT, subst_coeffScale, subst_coeffZero]
  ipra_scope k sh Δ shifting [p, F, M, V]
  have hdvd := dvd_of_scale_one_zero p' F' V' k hp hz hk
  exact (mod_mat_vec_term_at p' F' M' V' k).eqTrans
    (ModularCoefficients.coeff_scale_dvd p' F' (entry V' k) (entry M' k) hp hdvd)

omit [MonicCoefficients] in
/-- `modMatVecBody` preserves zero modulo `p` (`modPKernelPres`). -/
theorem mod_mat_vec_kernel_pres (p F M : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] modPKernelPres modMatVecBody p F (modMatVecData p F M) := by
  unfold modPKernelPres
  ipra_enter [hz] with [hp] using [subst_coeffScale, subst_coeffZero, subst_inst2, subst_modMatVecData]
  let V : PTm (n + 1) := var 0
  let p' := Syn.shift p
  let F' := Syn.shift F
  let M' := Syn.shift M
  have hmv0 := mod_mat_vec_zero_of_scale_zero p' F' M' V hp hz
  have hout := (scalar_right_congr p' F' one
    ((inst2_modMatVecBody p' F' M' V).eqTrans hmv0)).eqTrans (scalar_zero_vec p' F' one)
  simpa only [V, p', F', M', Syn.shift, subst_modMatVecData] using hout

/-- Mod-`p` right-inverse certificate for a column table `M` against `powerBasisMatrix q F r s X`:
each column `k < F` of `M` evaluates under `packedEval q F r s X F` to `basis p F k` modulo `p`. -/
def modPowerBasisRightInv (p q F r s X M : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one
      (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift F)
        (entry (Syn.shift M) (var 0))) ≐
      basis (Syn.shift p) (Syn.shift F) (var 0))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst modPowerBasisRightInv [subst_coeffScale, subst_packedEval, subst_entry, subst_basis,
  Syn.subst_shift, Syn.shift_subst]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod_mat_vec_sum_reduced (p F K M R : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffScale p F one
      (coeffSum modMatVecTerm p F K (pairT (pairT p F) (pairT M R))) ≐
      coeffSum modMatVecTerm p F K (pairT (pairT p F) (pairT M R)) := by
  refine fold_scale modMatVecTerm modMatVecTerm p F one K _ _ hp ?_
  ipra_enter [_hj] with [hp] using [subst_pairT]
  ipra_scope j sh Δ shifting [p, F, M, R]
  exact (scalar_right_congr p' F' one (mod_mat_vec_term_at p' F' M' R' j)).eqTrans
    ((coeff_scale_one_scale p' F' (entry R' j) (entry M' j) hp).eqTrans
      (mod_mat_vec_term_at p' F' M' R' j).eqSymm)

omit [MonicCoefficients] in
private theorem mod_mat_vec_eval_point (p q F r s X M R : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hM : Γ ⊢[PRAAx] modPowerBasisRightInv p q F r s X M) :
    Γ ⊢[PRAAx] coeffScale p F one
        (packedEval q F r s X F (inst2 modMatVecBody R (modMatVecData p F M))) ≐
      coeffScale p F one R := by
  have posp := le_trans Common.one_le_two hp
  have hz_p : Γ ⊢[PRAAx] coeffScale p F one (coeffZero p F) ≐
      coeffScale p F one (coeffZero q F) := by
    refine (scalar_zero_vec p F one).eqTrans (scale_one_zero_of_dvd p F (coeffZero q F) posp ?_).eqSymm
    ipra_enter [hi] with [hq] using [subst_coeffZero, subst_entry]
    ipra_scope i sh Δ shifting [p, q, F]
    have hz := entry_congr (coeff_scale_zero q' F' (coeffZero q' F') hq).eqSymm (.eqRefl i)
    have hsc := scalar_vector_at (Γ := Δ) q' F' zero (coeffZero q' F') i hi
    rw [← CoordinateCoefficients.coordinate_scale] at hsc
    have hze := hz.eqTrans (hsc.eqTrans ((congrAp2 remF (zero_mul _) (.eqRefl q')).eqTrans (rem_zero q')))
    exact (congrAp2 remF hze (.eqRefl p')).eqTrans (rem_zero p')
  have hpre (K : PTm n) : Γ ⊢[PRAAx] le K F ⟶
      coeffScale p F one
        (packedEval q F r s X F
          (coeffSum modMatVecTerm p F K (pairT (pairT p F) (pairT M R)))) ≐
      coeffSum basisSumBody p F K (pairT p (pairT F R)) := by
    ipra_induct K using [subst_coeffScale, subst_packedEval, subst_coeffSum, subst_pairT]
    · refine .impI ?_
      refine (scalar_right_congr p F one
        (monic_eval_congr q F r s X F (coeff_sum_zero modMatVecTerm p F _))).eqTrans ?_
      refine (packed_eval_mod_p_congr p q F r s X _ _ posp.wk hq.wk hd.wk hz_p.wk).eqTrans ?_
      exact (scalar_right_congr p F one (packed_eval_zero_vec q F r s X hq.wk)).eqTrans
        (hz_p.wk.eqSymm.eqTrans
          ((scalar_zero_vec p F one).eqTrans (coeff_sum_zero basisSumBody p F _).eqSymm))
    · ipra_step [ih] with [posp, hq, hd, hM] using
        [subst_coeffScale, subst_packedEval, subst_coeffSum, subst_pairT,
         subst_modPowerBasisRightInv]
      ipra_enter [hkF] with [ih, posp, hq, hd, hM] using
        [subst_coeffScale, subst_packedEval, subst_coeffSum, subst_pairT,
         subst_modPowerBasisRightInv]
      ipra_scope k sh Δ shifting [p, q, F, r, s, X, M, R]
      let S_k := coeffSum modMatVecTerm p' F' k (pairT (pairT p' F') (pairT M' R'))
      let T_k := coeffScale p' F' (entry R' k) (entry M' k)
      have ih' := ih.impE (le_trans (le_succ_self k) hkF)
      have hsum_step : Δ ⊢[PRAAx]
          coeffSum modMatVecTerm p' F' (succ k) (pairT (pairT p' F') (pairT M' R')) ≐
          coeffAdd p' F' S_k T_k :=
        (coeff_sum_succ modMatVecTerm p' F' k _).eqTrans
          (sum_congr p' F' (.eqRefl S_k) (mod_mat_vec_term_at p' F' M' R' k))
      have hadd_pq : Δ ⊢[PRAAx] coeffScale p' F' one (coeffAdd p' F' S_k T_k) ≐
          coeffScale p' F' one (coeffAdd q' F' S_k T_k) :=
        (coeff_add_reduced_any p' F' S_k T_k posp).eqTrans
          ((scale_p_of_add_q p' q' F' S_k T_k posp hq hd).eqTrans
            (sum_congr p' F'
              (mod_mat_vec_sum_reduced p' F' k M' R' posp)
              (coeff_scale_one_scale p' F' (entry R' k) (entry M' k) posp))).eqSymm
      have hsc_pq : Δ ⊢[PRAAx] coeffScale p' F' one T_k ≐
          coeffScale p' F' one (coeffScale q' F' (entry R' k) (entry M' k)) :=
        (coeff_scale_one_scale p' F' (entry R' k) (entry M' k) posp).eqTrans
          (scale_p_of_scale_q p' q' F' (entry R' k) (entry M' k) posp hq hd).eqSymm
      have hM_k : Δ ⊢[PRAAx]
          coeffScale p' F' one (packedEval q' F' r' s' X' F' (entry M' k)) ≐
          basis p' F' k := by
        have h0 := hM.allE k
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_coeffScale,
          subst_packedEval, subst_entry, subst_basis, PTm.subst_succ, PTm.subst_zero,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h0
        exact h0.impE hkF
      have hTk_ev : Δ ⊢[PRAAx] coeffScale p' F' one (packedEval q' F' r' s' X' F' T_k) ≐
          inst2 basisSumBody k (pairT p' (pairT F' R')) :=
        (packed_eval_mod_p_congr p' q' F' r' s' X' T_k _ posp hq hd hsc_pq).eqTrans
          ((scalar_right_congr p' F' one
            (packed_eval_scale_vec q' F' r' s' X' (entry R' k) (entry M' k) hq)).eqTrans
            ((scale_p_of_scale_q p' q' F' (entry R' k) _ posp hq hd).eqTrans
              (((scale_mul p' F' (entry R' k) one _ posp).eqTrans
                (scale_scalar_congr p' F' _ (Common.mul_one_right _))).eqSymm.eqTrans
                ((scalar_right_congr p' F' (entry R' k) hM_k).eqTrans
                  (coordinate_basis_at p' F' R' k).eqSymm))))
      exact (scalar_right_congr p' F' one (monic_eval_congr q' F' r' s' X' F' hsum_step)).eqTrans
        ((packed_eval_mod_p_congr p' q' F' r' s' X' _ _ posp hq hd hadd_pq).eqTrans
          ((scalar_right_congr p' F' one (packed_eval_add_vec q' F' r' s' X' S_k T_k hq)).eqTrans
            ((scale_p_of_add_q p' q' F' _ _ posp hq hd).eqTrans
              ((sum_congr p' F' ih' hTk_ev).eqTrans
                (coeff_sum_succ basisSumBody p' F' k _).eqSymm))))
  exact (scalar_right_congr p F one
    (monic_eval_congr q F r s X F (inst2_modMatVecBody p F M R))).eqTrans
    (((hpre F).impE (le_refl F)).eqTrans (coordinate_basis_sum p F R hp))

omit [MonicCoefficients] in
/-- Any column table `M` satisfying `modPowerBasisRightInv p q F r s X M` induces both
`modPRightInv` and `modPLeftInv` via `modMatVecBody`. -/
theorem mod_mat_vec_right_and_left_inv (p q F r s X M : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hM : Γ ⊢[PRAAx] modPowerBasisRightInv p q F r s X M) :
    let z₀ := modMatVecData p F M
    Γ ⊢[PRAAx]
      modPRightInv modMatVecBody p q F r s X z₀ ⋏
      modPLeftInv modMatVecBody p q F r s X z₀ := by
  intro z₀
  have posp := le_trans Common.one_le_two hp
  have hright : Γ ⊢[PRAAx] modPRightInv modMatVecBody p q F r s X z₀ := by
    unfold modPRightInv
    ipra_enter [_hR] with [hp, hq, hd, hM] using
      [subst_coeffScale, subst_packedEval, subst_inst2, subst_modMatVecData,
       subst_modPowerBasisRightInv]
    let R : PTm (n + 1) := var 0
    have hout := mod_mat_vec_eval_point (Syn.shift p) (Syn.shift q) (Syn.shift F)
      (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift M) R hp hq hd hM
    simpa only [R, z₀, Syn.shift, subst_modMatVecData] using hout
  exact .andI hright
    (mod_p_left_inv_of_right_inv modMatVecBody p q F r s X z₀ posp hq hd
      (mod_mat_vec_congruent p F M posp) hright)

/-- **Power-Basis Matrix Monic Presentation Isomorphism Theorem**:
Given an `F`-column table `M` certifying `[1, X_to, ..., X_to^(F-1)] · M ≡ I_F (mod p)`, constructs
the degree-`F` monic relation `R_alt` automatically and establishes the full two-sided coefficient
algebra isomorphism `(p^k, F, R_alt, S_alt) ↔ (p^k, F, R_tower, S_tower)`. -/
theorem power_basis_matrix_monic_iso (p k F S_alt R_tower S_tower X_to M : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p k) F))
    (hM : Γ ⊢[PRAAx] modPowerBasisRightInv p (pw p k) F R_tower S_tower X_to M) :
    let q := pw p k
    let z₀ := modMatVecData p F M
    let R_alt := powerBasisRelation modMatVecBody p q F R_tower S_tower X_to z₀ k
    let fwdData := packedEvalData q F R_tower S_tower X_to F
    let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ k
    Γ ⊢[PRAAx]
      lt R_alt (pw q F) ⋏
      coeffHom packedEvalBody q F R_alt S_alt q F R_tower S_tower fwdData ⋏
      coeffHom (padicLiftBody modMatVecBody) q F R_tower S_tower q F R_alt S_alt bwdData ⋏
      Fm.all (inst2 packedEvalBody (inst2 (padicLiftBody modMatVecBody) (var 0) (Syn.shift bwdData))
        (Syn.shift fwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) ⋏
      Fm.all (inst2 (padicLiftBody modMatVecBody) (inst2 packedEvalBody (var 0) (Syn.shift fwdData))
        (Syn.shift bwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) ⋏
      inst2 packedEvalBody (basis q F one) fwdData ≐ coeffScale q F one X_to ⋏
      inst2 (padicLiftBody modMatVecBody) X_to bwdData ≐ basis q F one := by
  intro q z₀ R_alt fwdData bwdData
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hinv := mod_mat_vec_right_and_left_inv p q F R_tower S_tower X_to M hp posq hd hM
  have hiso := tower_auto_monic_presentation_iso modMatVecBody p k F S_alt R_tower S_tower X_to z₀
    hp hk hF hr (mod_mat_vec_congruent p F M posp) hinv.andE₁ (mod_mat_vec_kernel_pres p F M posp)
  exact .andI hiso.andE₁ (.andI hiso.andE₂.andE₁ (.andI hiso.andE₂.andE₂.andE₁
    (.andI hiso.andE₂.andE₂.andE₂.andE₁ (.andI hiso.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI hiso.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ hiso.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁)))))

/-- Transport `WordRead.normalizedRead = clearedScalar` directly along a matrix-certified
power-basis isomorphism. -/
theorem power_basis_matrix_normalized_read
    (p D d L F S_alt R_tower S_tower X_to M X_tower V_tower Y_tower j l y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p (d + d)) F))
    (hM : Γ ⊢[PRAAx] modPowerBasisRightInv p (pw p (d + d)) F R_tower S_tower X_to M)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
        (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift X_tower)
        (Syn.shift V_tower) (Syn.shift Y_tower) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
        (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    let z₀ := modMatVecData p F M
    let R_alt := powerBasisRelation modMatVecBody p q F R_tower S_tower X_to z₀ (d + d)
    let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ (d + d)
    let X_alt := inst2 (padicLiftBody modMatVecBody) X_tower bwdData
    let V_alt := inst2 (padicLiftBody modMatVecBody) V_tower bwdData
    let Y_alt := jetMap (padicLiftBody modMatVecBody) (wordLength d L) bwdData Y_tower
    Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar p d F R_alt S_alt y) l ⋏
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j zero ≐
        WordRead.normalizedRead p D d L F R_tower S_tower X_tower V_tower Y_tower j zero := by
  intro q z₀ R_alt bwdData X_alt V_alt Y_alt
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd1 (le_add_right d d)
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd_dvd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hinv := mod_mat_vec_right_and_left_inv p q F R_tower S_tower X_to M hp posq hd_dvd hM
  have hrel := power_basis_relation_spec modMatVecBody p q F S_alt R_tower S_tower X_to z₀ (d + d)
    posp hq hd_dvd hdvd hF hr hinv.andE₁
  have htr := monic_presentation_iso_normalized_read modMatVecBody p D d L F R_alt S_alt
    R_tower S_tower X_to z₀ X_tower V_tower Y_tower X_alt V_alt Y_alt j l y
    hp hd1 hF hrel.andE₁ hr hrel.andE₂.andE₂ hinv.andE₁ hinv.andE₂
    (mod_mat_vec_kernel_pres p F M posp) w (.eqRefl _) (.eqRefl _) (.eqRefl _) hall
  exact .andI htr.andE₂.andE₁ htr.andE₂.andE₂.andE₂

end PowerBasisMatrixCertificate

/-! ## Section 3: Unconditional Algebraic Proposition `fr:prop:monic` for `γ = W + X` -/

section TowerGammaPowerBasis

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Parameter tuple `(p, F, N, A, D, a, T, S₂, m)` for the mod-`p` Frobenius/E-basis inverse of
`γ = W + X`. -/
def towerFrobInvData (p F N A D a T S₂ m : PTm n) : PTm n :=
  pairT (pairT (pairT p F) (pairT N A)) (pairT (pairT D a) (pairT (pairT T S₂) m))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerFrobInvData

/-- Explicit mod-`p` inverse `Ψ₀(R_vec, z₀)` for evaluation at `γ = W + X`:
expands `1 •_p R_vec` in the mod-`p` `(wF, z)` `E`-basis via `towerEDigits` at `k = 1`, then
re-evaluates those `E`-coefficients on `(wF, y -_p wF)` so evaluation at `γ̄ = wF +_p z` sends
`wF ↦ wF` and `y -_p wF ↦ z`. -/
def towerFrobInvValue (p F N A D a T S₂ m R_vec : PTm n) : PTm n :=
  let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
  let y := basis p F one
  let z := packedEval p F rD T y (succ a) A
  let wF := coeffPower p F rD T y (pw p m)
  let c₂ := packedEval p F rD T y (pred D * a)
    (scalarQuotient p S₂ N A a (coeffSub p F wF y) (pred D * a))
  let M_R := towerEDigits p F rD T y z c₂ N A D a S₂ (coeffZero p F) p
    (coeffScale p F one R_vec) one
  sel (eqb (packResidueVector p F R_vec) zero)
    (coeffZero p F)
    (towerEEval p F rD T wF (coeffSub p F y wF) a D M_R)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem subst_towerFrobInvValue {k : ℕ} (σ : Fin n → PTm k) (p F N A D a T S₂ m R_vec : PTm n) :
    Syn.subst σ (towerFrobInvValue p F N A D a T S₂ m R_vec) =
      towerFrobInvValue (Syn.subst σ p) (Syn.subst σ F) (Syn.subst σ N) (Syn.subst σ A)
        (Syn.subst σ D) (Syn.subst σ a) (Syn.subst σ T) (Syn.subst σ S₂) (Syn.subst σ m)
        (Syn.subst σ R_vec) := by
  simp [towerFrobInvValue, sel, eqb, subst_packResidueVector, subst_coeffZero, subst_towerEEval,
    subst_coeffSub, subst_towerEDigits, subst_coeffScale, subst_packedEval, subst_scalarQuotient,
    subst_coeffPower, subst_generatorRelation, subst_substitutionVector, subst_basis, pw]

/-- `PTm 2` body `(R_vec, z₀) ↦ towerFrobInvValue ... R_vec`. -/
def towerFrobInvBody : PTm 2 :=
  let d := var 1
  let L := fstT d
  let pF := fstT L
  let NA := sndT L
  let R := sndT d
  let Da := fstT R
  let TSm := sndT R
  let TS := fstT TSm
  towerFrobInvValue (fstT pF) (sndT pF) (fstT NA) (sndT NA)
    (fstT Da) (sndT Da) (fstT TS) (sndT TS) (sndT TSm) (var 0)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem inst2_towerFrobInvBody (p F N A D a T S₂ m R_vec : PTm n) :
    Γ ⊢[PRAAx] inst2 towerFrobInvBody R_vec (towerFrobInvData p F N A D a T S₂ m) ≐
      towerFrobInvValue p F N A D a T S₂ m R_vec := by
  ipra_eval [towerFrobInvBody, towerFrobInvData, subst_towerFrobInvValue]

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
private theorem tower_frob_inv_congr_scale_one
    (p F N A D a T S₂ m A_vec B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hAB : Γ ⊢[PRAAx] coeffScale p F one A_vec ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] towerFrobInvValue p F N A D a T S₂ m A_vec ≐
      towerFrobInvValue p F N A D a T S₂ m B := by
  have hpack := pack_residue_congr_scale_one p F A_vec B hp hAB
  dsimp only [towerFrobInvValue]
  ipra_rw [hpack, hAB] using [sel, eqb, subst_towerEEval, subst_towerEDigits]

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- `towerFrobInvBody` respects mod-`p` congruence (`modPCongruent`). -/
theorem tower_frob_inv_congruent (p F N A D a T S₂ m : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] modPCongruent towerFrobInvBody p F (towerFrobInvData p F N A D a T S₂ m) := by
  unfold modPCongruent modPCongruentRow
  ipra_enter with [hp] using [subst_coeffScale, subst_inst2, subst_towerFrobInvData]
  ipra_enter [hAB] with [hp] using [subst_coeffScale, subst_inst2, subst_towerFrobInvData]
  let B : PTm (n + 2) := var 0
  let A_vec : PTm (n + 2) := var 1
  let p'' := Syn.shift (Syn.shift p)
  let F'' := Syn.shift (Syn.shift F)
  let N'' := Syn.shift (Syn.shift N)
  let A'' := Syn.shift (Syn.shift A)
  let D'' := Syn.shift (Syn.shift D)
  let a'' := Syn.shift (Syn.shift a)
  let T'' := Syn.shift (Syn.shift T)
  let S₂'' := Syn.shift (Syn.shift S₂)
  let m'' := Syn.shift (Syn.shift m)
  have hval := tower_frob_inv_congr_scale_one p'' F'' N'' A'' D'' a'' T'' S₂'' m'' A_vec B hp hAB
  have hout := scalar_right_congr p'' F'' one
    ((inst2_towerFrobInvBody p'' F'' N'' A'' D'' a'' T'' S₂'' m'' A_vec).eqTrans
      (hval.eqTrans (inst2_towerFrobInvBody p'' F'' N'' A'' D'' a'' T'' S₂'' m'' B).eqSymm))
  simpa only [A_vec, B, p'', F'', N'', A'', D'', a'', T'', S₂'', m'', Syn.shift,
    subst_towerFrobInvData] using hout

omit [MonicCoefficients] [PackedMonicCoefficients] in
/-- `towerFrobInvBody` preserves zero modulo `p` (`modPKernelPres`). -/
theorem tower_frob_inv_kernel_pres (p F N A D a T S₂ m : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] modPKernelPres towerFrobInvBody p F (towerFrobInvData p F N A D a T S₂ m) := by
  unfold modPKernelPres
  ipra_enter [hz] with [hp] using
    [subst_coeffScale, subst_coeffZero, subst_inst2, subst_towerFrobInvData]
  ipra_scope V sh Δ shifting [p, F, N, A, D, a, T, S₂, m]
  have hp0 : Δ ⊢[PRAAx] packResidueVector p' F' V ≐ zero :=
    (pack_residue_eq_zero_iff p' F' V hp).andE₂.impE hz
  have hval : Δ ⊢[PRAAx] towerFrobInvValue p' F' N' A' D' a' T' S₂' m' V ≐ coeffZero p' F' :=
    sel_one (eqb_of_eq hp0)
  have hout := (scalar_right_congr p' F' one
    ((inst2_towerFrobInvBody p' F' N' A' D' a' T' S₂' m' V).eqTrans hval)).eqTrans
    (scalar_zero_vec p' F' one)
  simpa only [V, p', F', N', A', D', a', T', S₂', m', Syn.shift, subst_towerFrobInvData] using hout

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem coeff_map_tower_e_eval (ψ : PTm 2) (p F rD T x W_src X_src a D M : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom ψ p F rD T p F rD T x) :
    Γ ⊢[PRAAx] inst2 ψ (towerEEval p F rD T W_src X_src a D M) x ≐
      towerEEval p F rD T (inst2 ψ W_src x) (inst2 ψ X_src x) a D M := by
  have hpre (K : PTm n) : Γ ⊢[PRAAx] le K D ⟶
      inst2 ψ (towerEval p F rD T X_src K (towerEImages p F rD T W_src a D M)) x ≐
      towerEval p F rD T (inst2 ψ X_src x) K (towerEImages p F rD T (inst2 ψ W_src x) a D M) := by
    ipra_induct K using [subst_inst2, subst_towerEval, subst_towerEImages]
    · ipra_enter [_h0] with [hom] using
        [subst_inst2, subst_towerEval, subst_towerEImages, subst_coeffHom]
      exact (congrInst2 ψ (tower_eval_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
        (hom.andE₁.eqTrans (tower_eval_zero _ _ _ _ _ _).eqSymm)
    · ipra_step [ih] with [hp, hom] using
        [subst_inst2, subst_towerEval, subst_towerEImages, subst_coeffHom]
      ipra_enter [hkD] with [ih, hp, hom] using
        [subst_inst2, subst_towerEval, subst_towerEImages, subst_coeffHom]
      ipra_scope k sh Δ shifting [p, F, rD, T, x, W_src, X_src, a, D, M]
      have ih' := ih.impE (le_trans (le_succ_self k) hkD)
      have hsL := tower_e_prefix_succ (Γ := Δ) p' F' rD' T' W_src' X_src' a' D' k M' hkD
      have hsR := tower_e_prefix_succ (Γ := Δ) p' F' rD' T' (inst2 ψ W_src' x') (inst2 ψ X_src' x') a' D' k M' hkD
      have hterm : Δ ⊢[PRAAx]
          inst2 ψ (coeffMul p' F' rD' T' (coeffPower p' F' rD' T' X_src' k)
            (packedEval p' F' rD' T' W_src' a' (entry M' k))) x' ≐
          coeffMul p' F' rD' T' (coeffPower p' F' rD' T' (inst2 ψ X_src' x') k)
            (packedEval p' F' rD' T' (inst2 ψ W_src' x') a' (entry M' k)) :=
        (coeff_map_mul ψ p' F' rD' T' p' F' rD' T' x' _ _ hom).eqTrans
          (mul_pair_congr p' F' rD' T'
            (coeff_map_power ψ p' F' rD' T' p' F' rD' T' x' X_src' k hom)
            (coeff_map_packed_eval ψ p' F' rD' T' p' F' rD' T' x' W_src' a' (entry M' k) hp hp hom))
      exact (congrInst2 ψ hsL (.eqRefl x')).eqTrans
        ((coeff_map_add ψ p' F' rD' T' p' F' rD' T' x' _ _ hom).eqTrans
          ((sum_congr p' F' ih' hterm).eqTrans hsR.eqSymm))
  exact (hpre D).impE (le_refl D)

omit [PackedMonicCoefficients] in
private theorem tower_e_expansion_mod_p (p F rD T N A D a S₂ y z wF c₂ R_vec : PTm n)
    (h2p : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (haN : Γ ⊢[PRAAx] lt a N) (leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hX : Γ ⊢[PRAAx] z ≐ packedEval p F rD T y (succ a) A)
    (hY : Γ ⊢[PRAAx] y ≐ basis p F one)
    (hW : Γ ⊢[PRAAx] wF ≐ coeffAdd p F y (coeffMul p F rD T z c₂))
    (hz_nil : Γ ⊢[PRAAx] coeffPower p F rD T z D ≐ coeffZero p F) :
    Γ ⊢[PRAAx] towerEEval p F rD T wF z a D
        (towerEDigits p F rD T y z c₂ N A D a S₂ (coeffZero p F) p R_vec one) ≐
      coeffScale p F one R_vec := by
  have posp := le_trans Common.one_le_two h2p
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have hp1 : Γ ⊢[PRAAx] pw p one ≐ p := pw_one p
  have h2_pw : Γ ⊢[PRAAx] le two (pw p one) := le_congr (.eqRefl two) hp1.eqSymm h2p
  have hrD_pw : Γ ⊢[PRAAx] lt rD (pw (pw p one) F) :=
    lt_congr (.eqRefl rD) (congrAp2 powF (.eqRefl F) hp1.eqSymm) hrD
  have hG_p : Γ ⊢[PRAAx] polyMonic p two (weightedRoot p zero zero) S₂ N (scalarImage p two N A) a :=
    scalar_image_monic p p two (weightedRoot p zero zero) S₂ N A a
      h2p posp selfp Common.one_le_two (weighted_root_lt p zero two zero posp Common.one_le_two)
      haN leadp highp
  have hG_pw : Γ ⊢[PRAAx] polyMonic (pw p one) two (weightedRoot (pw p one) zero zero) S₂ N
      (scalarImage (pw p one) two N A) a := by
    ipra_rw [hp1] using [subst_polyMonic, subst_weightedRoot, subst_scalarImage]
    exact hG_p
  have hX_pw : Γ ⊢[PRAAx] z ≐ packedEval (pw p one) F rD T y (succ a) A := by
    ipra_rw [hp1] using [subst_packedEval]; exact hX
  have hY_pw : Γ ⊢[PRAAx] y ≐ basis (pw p one) F one := by
    ipra_rw [hp1] using [subst_basis]; exact hY
  have hW_pw : Γ ⊢[PRAAx] wF ≐ coeffAdd (pw p one) F y (coeffMul (pw p one) F rD T z c₂) := by
    ipra_rw [hp1] using [subst_coeffAdd, subst_coeffMul]; exact hW
  have hroot_pw : Γ ⊢[PRAAx] coeffPower (pw p one) F rD T z D ≐
      coeffScale (pw p one) F p (coeffZero p F) := by
    ipra_rw [hp1] using [subst_coeffPower, subst_coeffScale]
    exact hz_nil.eqTrans (scalar_zero_vec p F p).eqSymm
  have hexp := tower_e_expansion p one F rD T N A D a S₂ (coeffZero p F) y z wF c₂ R_vec
    h2_pw hF hrD_pw hD hFD size hG_pw hX_pw hY_pw hW_pw hroot_pw
  dsimp only at hexp
  ipra_rw [hp1] at hexp using [subst_towerEEval, subst_towerEDigits, subst_coeffScale]
  exact hexp

private theorem tower_frob_inv_eval_point
    (p k F N A D a S T T₀ U0 V S₂ s m R_vec : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le two a)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le D (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let γ := coeffAdd q F W X
    let z₀ := towerFrobInvData p F N A D a T S₂ m
    Γ ⊢[PRAAx]
      coeffScale p F one (packedEval q F R S γ F (inst2 towerFrobInvBody R_vec z₀)) ≐
        coeffScale p F one R_vec := by
  intro q R Y X u0 W γ z₀
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N :=
    lt_of_le_of_lt (Common.succ_le_succ (le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a)))) size
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt (le_succ_self a) sizeA
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (congrAp2 remF hA1 (.eqRefl p)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posp) h2p).andE₂
  have highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    ipra_enter [hi, hai] with [hd] using [subst_entry]
    exact dvd_trans_all hd ((high.allOpen.wk2.impE hi).impE hai)
  have hpred_pp : Γ ⊢[PRAAx] rem (pred p) p ≐ pred p :=
    (Division.div_mod_of_lt (Common.pos_of_one_le posp) (Common.pred_lt (Common.pos_of_one_le posp))).andE₂
  have hD_1E : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  let rD := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
  let y := basis p F one
  let z := packedEval p F rD T y (succ a) A
  let wF := coeffPower p F rD T y (pw p m)
  let γ_bar := coeffAdd p F wF z
  let φ := composeBody projectBody packedEvalBody
  let xD := pairT (pairT p F) (packedEvalData p F rD T y F)
  have hrD : Γ ⊢[PRAAx] lt rD (pw p F) := generator_relation_lt p F _ posp
  have data := tower_residue_parameter p q F F N A D D zero a S T U0
    h2p hq hd hF hFD size hF hFD (add_zero D) haN leadq high
  have hom_res : Γ ⊢[PRAAx] coeffHom φ q F R S p F rD T xD := data.andE₁
  have gen_res : Γ ⊢[PRAAx] inst2 φ Y xD ≐ y := data.andE₂.andE₁
  have hz_nil : Γ ⊢[PRAAx] coeffPower p F rD T z D ≐ coeffZero p F := data.andE₂.andE₂
  have hW_res : Γ ⊢[PRAAx] inst2 φ W xD ≐ wF :=
    tower_root_residue_unit p k F F N A D D zero a S T T₀ U0 V S₂ s m
      hp hk hF hFD size hF hFD hD (add_zero D) ha haN hA1 high inv sepk hm hFrob
  have hX_res : Γ ⊢[PRAAx] inst2 φ X xD ≐ z :=
    (coeff_map_packed_eval φ q F R S p F rD T xD Y (succ a) A posq posp hom_res).eqTrans
      (packed_eval_point_congr p F rD T (succ a) A gen_res)
  have hγ_res : Γ ⊢[PRAAx] inst2 φ γ xD ≐ γ_bar :=
    (coeff_map_add φ q F R S p F rD T xD W X hom_res).eqTrans (sum_congr p F hW_res hX_res)
  have hφ_eq_scale (U : PTm n) : Γ ⊢[PRAAx] inst2 φ U xD ≐ coeffScale p F one U := by
    have hcomp : Γ ⊢[PRAAx] inst2 φ U xD ≐
        packedEval p F rD T y F (inst2 projectBody U (pairT p F)) :=
      (compose_body projectBody packedEvalBody U (pairT p F) (packedEvalData p F rD T y F)).eqTrans
        (monic_eval_at p F rD T y F _)
    have hpr : Γ ⊢[PRAAx] inst2 projectBody U (pairT p F) ≐ coeffScale p F one U := by
      have hp0 := project_body (Γ := Γ) p F U
      change Γ ⊢[PRAAx] inst2 projectBody U (pairT p F) ≐ scalarVector p F one U at hp0
      rw [← CoordinateCoefficients.coordinate_scale] at hp0
      exact hp0
    exact hcomp.eqTrans ((monic_eval_congr p F rD T y F hpr).eqTrans
      ((monic_eval_self p F rD T (coeffScale p F one U) h2p hF hrD).eqTrans
        (coeff_scale_one_scale p F one U posp)))
  have hy_red : Γ ⊢[PRAAx] coeffScale p F one y ≐ y := generator_reduced p F rD T h2p hF hrD
  have hz_red : Γ ⊢[PRAAx] coeffScale p F one z ≐ z := monic_eval_reduced p F rD T y (succ a) A posp
  have hpm1 : Γ ⊢[PRAAx] le one (pw p m) := le_trans hD hm
  have hwF_red : Γ ⊢[PRAAx] coeffScale p F one wF ≐ wF := one_scaled_power p F rD T y (pw p m) posp hpm1
  have hγbar_red : Γ ⊢[PRAAx] coeffScale p F one γ_bar ≐ γ_bar :=
    coeff_scale_one_add p F wF z posp hwF_red hz_red
  have hAp := scalar_image_vanish p p F N A a posp posp selfp highp
  have topp := scalar_image_top p p F rD T N A a h2p posp selfp hF1 hrD haN leadp
  let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  have hr1_lt : Γ ⊢[PRAAx] lt r1 (pw p a) := generator_relation_lt p a _ posp
  have hAp1 := scalar_image_vanish p p a N A a posp posp selfp highp
  have topp1 := scalar_image_top p p a r1 T₀ N A a h2p posp selfp ha1 hr1_lt haN leadp
  have hom_t := tower_truncation_hom p F a N A D one (pred D) a T T₀ h2p hF hFD size ha (one_mul a) hD_1E hAp1 topp1
  let xk := packedEvalData p a r1 T₀ (basis p a one) F
  have gen_t : Γ ⊢[PRAAx] inst2 packedEvalBody y xk ≐ basis p a one :=
    (monic_eval_at p a r1 T₀ (basis p a one) F y).eqTrans
      ((monic_eval_basis p a r1 T₀ (basis p a one) F one h2p ha1 hr1_lt hF).eqTrans
        (generator_power p a r1 T₀ one h2p ha hr1_lt ha))
  have same_wy : Γ ⊢[PRAAx] inst2 packedEvalBody wF xk ≐ inst2 packedEvalBody y xk :=
    (coeff_map_power packedEvalBody p F rD T p a r1 T₀ xk y (pw p m) hom_t).eqTrans
      (((coeff_power_congr p a r1 T₀ gen_t (.eqRefl (pw p m))).eqTrans hFrob).eqTrans gen_t.eqSymm)
  have hz_diff : Γ ⊢[PRAAx] packedEval p a r1 T₀ (basis p a one) F (coeffSub p F wF y) ≐ coeffZero p a :=
    (monic_eval_at p a r1 T₀ (basis p a one) F _).eqSymm.eqTrans
      (coeff_map_difference packedEvalBody p p F rD T a r1 T₀ xk wF y h2p h2p hpred_pp hF1 hrD ha1 hr1_lt hom_t same_wy)
  let c₂ := packedEval p F rD T y (pred D * a) (scalarQuotient p S₂ N A a (coeffSub p F wF y) (pred D * a))
  have hkern := tower_truncation_kernel_p p F N A D a T T₀ S₂ (coeffSub p F wF y)
    h2p hF hFD hD size ha haN leadp highp hz_diff
  have hw0 : Γ ⊢[PRAAx] wF ≐ coeffAdd p F y (coeffMul p F rD T z c₂) :=
    (coeff_add_of_sub p F (coeffMul p F rD T z c₂) y wF posp hy_red hwF_red
      ((coeff_add_reduced_any p F wF (coeffScale p F (pred p) y) posp).eqSymm.eqTrans hkern).eqSymm).eqSymm.eqTrans
      (add_comm_vec p F _ y)
  have hfw : Γ ⊢[PRAAx] packedEval p F rD T wF (succ a) A ≐ coeffZero p F :=
    (tower_eval_scalar p F rD T wF N A a h2p hF1 hrD hAp (le_of_lt sizeA)).eqSymm.eqTrans
      (frobenius_root p F N A D a T m hp hF hFD size hAp topp hm)
  have hz_unit : Γ ⊢[PRAAx] z ≐ coeffMul p F rD T z (coeffUnit p F rD T) :=
    ((coeff_mul_comm p F rD T z _ posp hF1).eqTrans
      ((monic_unit_action p F rD T z h2p hF1 hrD).eqTrans hz_red)).eqSymm
  let Q := packedEvalShiftDiff p F rD T wF z (coeffUnit p F rD T) (succ a) A
  have hf_γbar : Γ ⊢[PRAAx] packedEval p F rD T γ_bar (succ a) A ≐ coeffMul p F rD T z Q := by
    have hsh := packed_eval_shift_diff p F rD T wF z (coeffUnit p F rD T) γ_bar (succ a) A h2p hF1 hrD
      (sum_congr p F (.eqRefl wF) hz_unit)
    exact hsh.eqTrans
      ((sum_congr p F hfw (.eqRefl _)).eqTrans
        (coeff_zero_add_of_red p F _ posp (one_product p F rD T z Q posp)))
  have hroot_γbar : Γ ⊢[PRAAx]
      coeffPower p F rD T (towerEval p F rD T γ_bar N (scalarImage p F N A)) D ≐
      packedEval p F rD T γ_bar F (coeffZero p F) := by
    have htev := tower_eval_scalar p F rD T γ_bar N A a h2p hF1 hrD hAp (le_of_lt sizeA)
    have hpow0 : Γ ⊢[PRAAx] coeffPower p F rD T (coeffMul p F rD T z Q) D ≐ coeffZero p F :=
      (coeff_power_product p F rD T z Q D h2p hF1 hrD).eqTrans
        ((mul_pair_congr p F rD T hz_nil (.eqRefl _)).eqTrans (empty_left_product p F rD T _))
    exact (coeff_power_congr p F rD T (htev.eqTrans hf_γbar) (.eqRefl D)).eqTrans
      (hpow0.eqTrans (packed_eval_zero_vec p F rD T γ_bar posp).eqSymm)
  let d_γbar := packedEvalData p F rD T γ_bar F
  have hom_γbar : Γ ⊢[PRAAx] coeffHom packedEvalBody p F rD T p F rD T d_γbar :=
    substitution_hom p F N A D a T (coeffZero p F) F rD T γ_bar h2p hF hFD size hF1 hrD hAp topp hroot_γbar
  have hγbar_one : Γ ⊢[PRAAx] coeffPower p F rD T γ_bar one ≐ γ_bar :=
    (coeff_power_succ p F rD T γ_bar zero).eqTrans
      ((mul_pair_congr p F rD T (coeff_power_zero p F rD T γ_bar) (.eqRefl γ_bar)).eqTrans
        ((monic_unit_action p F rD T γ_bar h2p hF1 hrD).eqTrans hγbar_red))
  have himg_y : Γ ⊢[PRAAx] inst2 packedEvalBody y d_γbar ≐ γ_bar :=
    (monic_eval_at p F rD T γ_bar F y).eqTrans
      ((monic_eval_basis p F rD T γ_bar F one h2p hF1 hrD hF).eqTrans hγbar_one)
  let R0 := generatorRelation p a (residueVector p a A)
  have hr1_eq_R0 : Γ ⊢[PRAAx] r1 ≐ R0 :=
    generatorRelation_one_eq_residue p a N A h2p ha (le_of_lt haN)
  have hFrob_R0 : Γ ⊢[PRAAx] coeffPower p a R0 T₀ (basis p a one) (pw p m) ≐ basis p a one := by
    ipra_rw [hr1_eq_R0.eqSymm] using [subst_coeffPower]
    exact hFrob
  have hR0_lt : Γ ⊢[PRAAx] lt R0 (pw p a) := generator_relation_lt p a _ posp
  have hom_inc := residue_inclusion p F N A D a T T₀ m hp hF hFD size ha (le_of_lt sizeA) hAp topp hA1 hm
  have hwF_one : Γ ⊢[PRAAx] coeffPower p F rD T wF one ≐ wF :=
    (coeff_power_succ p F rD T wF zero).eqTrans
      ((mul_pair_congr p F rD T (coeff_power_zero p F rD T wF) (.eqRefl wF)).eqTrans
        ((monic_unit_action p F rD T wF h2p hF1 hrD).eqTrans hwF_red))
  have hw_inc_img : Γ ⊢[PRAAx]
      inst2 packedEvalBody (basis p a one) (packedEvalData p F rD T wF a) ≐ wF :=
    (monic_eval_at p F rD T wF a (basis p a one)).eqTrans
      ((monic_eval_basis p F rD T wF a one h2p hF1 hrD ha).eqTrans hwF_one)
  have hwF_fix : Γ ⊢[PRAAx] coeffPower p F rD T wF (pw p m) ≐ coeffScale p F one wF :=
    (power_exponent_congr p F rD T wF (congrAp2 powF (Common.mul_one_right m).eqSymm (.eqRefl p))).eqTrans
      (tower_frob_image_pow_self packedEvalBody p a R0 T₀ F rD T
        (packedEvalData p F rD T wF a) wF m one h2p ha hR0_lt hF1 hrD hom_inc hw_inc_img hFrob_R0)
  have hz_pow_m : Γ ⊢[PRAAx] coeffPower p F rD T z (pw p m) ≐ coeffZero p F :=
    coeff_power_zero_of_le p F rD T z D (pw p m) h2p hF1 hrD hz_nil hm
  have himg_wF : Γ ⊢[PRAAx] inst2 packedEvalBody wF d_γbar ≐ wF :=
    (coeff_map_power packedEvalBody p F rD T p F rD T d_γbar y (pw p m) hom_γbar).eqTrans
      ((coeff_power_congr p F rD T himg_y (.eqRefl (pw p m))).eqTrans
        ((tower_frobenius_gamma_pow p F rD T wF z m hp hF1 hrD hwF_fix hz_pow_m).eqTrans hwF_red))
  have himg_sub : Γ ⊢[PRAAx] inst2 packedEvalBody (coeffSub p F y wF) d_γbar ≐ z :=
    (coeff_map_sub_of_hom packedEvalBody p p F rD T F rD T d_γbar y wF
      h2p h2p selfp hF1 hrD hF1 hrD hom_γbar).eqTrans
      ((coeffSub_congr p F himg_y himg_wF).eqTrans
        ((coeffSub_congr p F (add_comm_vec p F wF z) (.eqRefl wF)).eqTrans
          (coeff_add_sub_cancel_of_red p F z wF posp hz_red hwF_red)))
  let U := inst2 towerFrobInvBody R_vec z₀
  have hbridge : Γ ⊢[PRAAx] coeffScale p F one (packedEval q F R S γ F U) ≐
      packedEval p F rD T γ_bar F U :=
    (hφ_eq_scale (packedEval q F R S γ F U)).eqSymm.eqTrans
      ((coeff_map_packed_eval φ q F R S p F rD T xD γ F U posq posp hom_res).eqTrans
        (packed_eval_point_congr p F rD T F U hγ_res))
  have hU_val : Γ ⊢[PRAAx] U ≐ towerFrobInvValue p F N A D a T S₂ m R_vec :=
    inst2_towerFrobInvBody p F N A D a T S₂ m R_vec
  refine hbridge.eqTrans ((monic_eval_congr p F rD T γ_bar F hU_val).eqTrans ?_)
  ipra_cases (eq_or_ne (packResidueVector p F R_vec) zero) as [hz_pack, hnz_pack]
    with [posp, h2p, hF, hrD, hD, hFD, size, haN, leadp, highp, hw0, hz_nil, hom_γbar,
          himg_wF, himg_sub]
  · have hsel0 : _ ⊢[PRAAx] towerFrobInvValue p F N A D a T S₂ m R_vec ≐ coeffZero p F :=
      sel_one (eqb_of_eq hz_pack)
    have hR0_vec : _ ⊢[PRAAx] coeffScale p F one R_vec ≐ coeffZero p F :=
      (pack_residue_eq_zero_iff p F R_vec posp).andE₁.impE hz_pack
    exact (monic_eval_congr p F rD T γ_bar F hsel0).eqTrans
      ((packed_eval_zero_vec p F rD T γ_bar posp).eqTrans hR0_vec.eqSymm)
  · let M_R := towerEDigits p F rD T y z c₂ N A D a S₂ (coeffZero p F) p
      (coeffScale p F one R_vec) one
    let E_R := towerEEval p F rD T wF (coeffSub p F y wF) a D M_R
    have hsel1 : _ ⊢[PRAAx] towerFrobInvValue p F N A D a T S₂ m R_vec ≐ E_R :=
      sel_zero (eqb_of_ne hnz_pack)
    have hev_E : _ ⊢[PRAAx] packedEval p F rD T γ_bar F E_R ≐
        towerEEval p F rD T wF z a D M_R :=
      (monic_eval_at p F rD T γ_bar F E_R).eqSymm.eqTrans
        ((coeff_map_tower_e_eval packedEvalBody p F rD T d_γbar wF (coeffSub p F y wF)
          a D M_R posp hom_γbar).eqTrans
          (tower_e_eval_congr p F rD T himg_wF himg_sub (.eqRefl D) (.eqRefl M_R)))
    have hexp_R := tower_e_expansion_mod_p p F rD T N A D a S₂ y z wF c₂
      (coeffScale p F one R_vec) h2p hF hrD hD hFD size haN leadp highp
      (.eqRefl z) (.eqRefl y) hw0 hz_nil
    exact (monic_eval_congr p F rD T γ_bar F hsel1).eqTrans
      (hev_E.eqTrans (hexp_R.eqTrans (coeff_scale_one_scale p F one R_vec posp)))

private def highDvdAbove (q N a A : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
    dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst highDvdAbove [subst_lt, dvd, subst_ap2, subst_entry, Syn.subst_shift, Syn.shift_subst]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem eval_power_all_of_hom
    (q F R_alt S_alt R S fwdData X_alt X : PTm n)
    (hfwd : Γ ⊢[PRAAx] coeffHom packedEvalBody q F R_alt S_alt q F R S fwdData)
    (hX : Γ ⊢[PRAAx] inst2 packedEvalBody X_alt fwdData ≐ X) :
    Γ ⊢[PRAAx] Fm.all
      (inst2 packedEvalBody
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_alt) (Syn.shift S_alt)
          (Syn.shift X_alt) (var 0)) (Syn.shift fwdData) ≐
        coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift X) (var 0)) := by
  ipra_enter with [hfwd, hX] using [subst_inst2, subst_coeffPower, subst_coeffHom]
  exact (coeff_map_power packedEvalBody (Syn.shift q) (Syn.shift F) (Syn.shift R_alt)
    (Syn.shift S_alt) (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift fwdData) (Syn.shift X_alt) (var 0) hfwd).eqTrans
    (coeff_power_congr (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      hX (.eqRefl (var 0)))

/-- **Algebraic Mod-`p` Right and Left Inverse Theorem for `γ = W + X` (`fr:prop:monic`)**:
In any tower `𝒜' = (ℤ/p^k)[Y]/(f₀(Y)^D - p U₀)` with separable monic `f₀` of degree `a`,
Frobenius period `m` (`p^m ≥ D`, `w₀^(p^m) = w₀`), and `γ = W + X`, `towerFrobInvBody` is both a
mod-`p` right inverse and a mod-`p` left inverse to evaluation at `γ`. -/
theorem tower_frob_inv_right_and_left_inv
    (p k F N A D a S T T₀ U0 V S₂ s m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le two a)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le D (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let γ := coeffAdd q F W X
    let z₀ := towerFrobInvData p F N A D a T S₂ m
    Γ ⊢[PRAAx]
      modPRightInv towerFrobInvBody p q F R S γ z₀ ⋏
      modPLeftInv towerFrobInvBody p q F R S γ z₀ := by
  intro q R Y X u0 W γ z₀
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hright : Γ ⊢[PRAAx] modPRightInv towerFrobInvBody p q F R S γ z₀ := by
    have high0 : Γ ⊢[PRAAx] highDvdAbove (pw p k) N a A := high
    unfold modPRightInv
    dsimp only [q, R, Y, X, u0, W, γ, z₀] at inv sepk hFrob ⊢
    ipra_enter [_hR] with [hp, hk, hF, hFD, size, hD, ha, hA1, high0, inv, sepk, hm, hFrob] using
      [subst_prime, subst_coeffScale, subst_packedEval, subst_inst2, subst_towerFrobInvData,
       subst_coeffAdd, subst_newtonRoot, subst_generatorRelation, subst_substitutionVector,
       subst_basis, subst_entry, subst_coeffMul, subst_coeffUnit, subst_packedDeriv,
       subst_coeffZero, subst_coeffPower, subst_highDvdAbove, pw]
    exact tower_frob_inv_eval_point (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift N)
      (Syn.shift A) (Syn.shift D) (Syn.shift a) (Syn.shift S) (Syn.shift T) (Syn.shift T₀)
      (Syn.shift U0) (Syn.shift V) (Syn.shift S₂) (Syn.shift s) (Syn.shift m) (var 0)
      hp hk hF hFD size hD ha hA1 high0 inv sepk hm hFrob
  exact .andI hright
    (mod_p_left_inv_of_right_inv towerFrobInvBody p q F R S γ z₀ posp posq hd
      (tower_frob_inv_congruent p F N A D a T S₂ m posp) hright)

/-- **Proposition `fr:prop:monic` in iPRA (`tower_gamma_power_basis_iso`)**:
For any tower `𝒜' = (ℤ/p^k)[Y]/(f₀(Y)^D - p U₀)` over prime `p` with separable monic `f₀` of
degree `a`, unit `(U₀, V)`, and Frobenius period `m` (`p^m ≥ D`, `w₀^(p^m) = w₀` in `k`),
`γ = W + X` generates `𝒜'` as a single-generator power basis of degree `F = D · a`:
`(p^k, F, R_alt, S_alt)` and `(p^k, F, R, S)` are isomorphic via `packedEvalBody` and
`padicLiftBody towerFrobInvBody`, sending `basis ↦ γ`, lifting `W ↦ W_alt`, `X ↦ X_alt`,
`U₀ ↦ U₀_alt` with `X_alt^D = p • U₀_alt`, and decoding `Φ(X_alt^j) = X^j` for all `j`. -/
theorem tower_gamma_power_basis_iso
    (p k F N A D a S_alt S T T₀ U0 V S₂ s m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le two a)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le D (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let γ := coeffAdd q F W X
    let z₀ := towerFrobInvData p F N A D a T S₂ m
    let R_alt := powerBasisRelation towerFrobInvBody p q F R S γ z₀ k
    let fwdData := packedEvalData q F R S γ F
    let bwdData := padicLiftParam p q F R S γ z₀ k
    let W_alt := inst2 (padicLiftBody towerFrobInvBody) W bwdData
    let X_alt := inst2 (padicLiftBody towerFrobInvBody) X bwdData
    let U0_alt := inst2 (padicLiftBody towerFrobInvBody) U0 bwdData
    Γ ⊢[PRAAx]
      lt R_alt (pw q F) ⋏
      coeffHom packedEvalBody q F R_alt S_alt q F R S fwdData ⋏
      coeffHom (padicLiftBody towerFrobInvBody) q F R S q F R_alt S_alt bwdData ⋏
      inst2 packedEvalBody (basis q F one) fwdData ≐ γ ⋏
      inst2 packedEvalBody W_alt fwdData ≐ W ⋏
      inst2 packedEvalBody X_alt fwdData ≐ X ⋏
      coeffPower q F R_alt S_alt X_alt D ≐ coeffScale q F p U0_alt ⋏
      Fm.all (inst2 packedEvalBody
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R_alt) (Syn.shift S_alt)
          (Syn.shift X_alt) (var 0)) (Syn.shift fwdData) ≐
        coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift X) (var 0)) := by
  intro q R Y X u0 W γ z₀ R_alt fwdData bwdData W_alt X_alt U0_alt
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N :=
    lt_of_le_of_lt (Common.succ_le_succ (le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a)))) size
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt (le_succ_self a) sizeA
  have selfq : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have hD_1E : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  have hpred_qp : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have hsep := tower_separable p q F N A D (pred D) a S T₀ U0 V S₂ s
    h2p hq hd hpred_qp hF hFD size ha hD_1E haN leadq high inv sepk
  have hAq := scalar_image_vanish q q F N A a posq posq selfq high
  have topq := scalar_image_top q q F R S N A a hq posq selfq hF1 hR haN leadq
  have hroot := tower_root p k F N A D a S U0 u0 _ hq hF hFD size (le_of_lt sizeA) hAq topq
    (monic_eval_reduced q F R S Y a s posq) hsep
  have hW_red : Γ ⊢[PRAAx] coeffScale q F one W ≐ W := hroot.andE₂.andE₁
  have hX_red : Γ ⊢[PRAAx] coeffScale q F one X ≐ X := monic_eval_reduced q F R S Y (succ a) A posq
  have hγ_red : Γ ⊢[PRAAx] coeffScale q F one γ ≐ γ := coeff_scale_one_add q F W X posq hW_red hX_red
  have hinv := tower_frob_inv_right_and_left_inv p k F N A D a S T T₀ U0 V S₂ s m
    hp hk hF hFD size hD ha hA1 high inv sepk hm hFrob
  have hiso := tower_auto_monic_presentation_iso towerFrobInvBody p k F S_alt R S γ z₀
    h2p hk hF hR (tower_frob_inv_congruent p F N A D a T S₂ m posp)
    hinv.andE₁ (tower_frob_inv_kernel_pres p F N A D a T S₂ m posp)
  have hR_alt := hiso.andE₁
  have hfwd := hiso.andE₂.andE₁
  have hbwd := hiso.andE₂.andE₂.andE₁
  have hrt := hiso.andE₂.andE₂.andE₂.andE₁
  have hgen : Γ ⊢[PRAAx] inst2 packedEvalBody (basis q F one) fwdData ≐ γ :=
    hiso.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans hγ_red
  have hrtW := hrt.allE W
  simp only [Fm.subst_eq, subst_inst2, subst_coeffScale, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hrtW
  have hW_ev : Γ ⊢[PRAAx] inst2 packedEvalBody W_alt fwdData ≐ W := hrtW.eqTrans hW_red
  have hrtX := hrt.allE X
  simp only [Fm.subst_eq, subst_inst2, subst_coeffScale, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hrtX
  have hX_ev : Γ ⊢[PRAAx] inst2 packedEvalBody X_alt fwdData ≐ X := hrtX.eqTrans hX_red
  have hX_alt_D : Γ ⊢[PRAAx] coeffPower q F R_alt S_alt X_alt D ≐ coeffScale q F p U0_alt :=
    (coeff_map_power (padicLiftBody towerFrobInvBody) q F R S q F R_alt S_alt bwdData X D hbwd).eqSymm.eqTrans
      ((congrInst2 (padicLiftBody towerFrobInvBody) hroot.andE₁ (.eqRefl bwdData)).eqTrans
        (coeff_map_scale_of_hom (padicLiftBody towerFrobInvBody) q F R S q F R_alt S_alt bwdData
          p U0 hq hF1 hR hq hF1 hR_alt hbwd))
  have hX_pows := eval_power_all_of_hom q F R_alt S_alt R S fwdData X_alt X hfwd hX_ev
  exact .andI hR_alt (.andI hfwd (.andI hbwd (.andI hgen (.andI hW_ev (.andI hX_ev (.andI hX_alt_D hX_pows))))))

end TowerGammaPowerBasis

/-! ## Section 4: Concrete Four-Site `γ = W + X` Power-Basis Realization (`p = 3, Φ₅, F = 32`) -/

section FourSiteGammaPowerBasis

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Concrete lifted `Φ₅`-root `W` in the four-site degree-`32` algebra `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)`. -/
def fourSiteW (S : PTm n) : PTm n :=
  newtonRoot fourSiteModulus (num 32) fourSiteRelation S (succ four)
    (cyclotomic5Seq fourSitePolyLen) (basis fourSiteModulus (num 32) one)
    (packedEval fourSiteModulus (num 32) fourSiteRelation S
      (basis fourSiteModulus (num 32) one) four cyclotomic5SepSeq)
    (num 8 * num 8)

/-- Concrete single power-basis generator `γ = W + X` of `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)`. -/
def fourSiteGamma (S : PTm n) : PTm n :=
  coeffAdd fourSiteModulus (num 32) (fourSiteW S) (fourSiteUniformizer S)

/-- Concrete mod-`3` Frobenius/E-basis inverse parameter data for `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)`. -/
def fourSiteFrobInvData (T S₂ : PTm n) : PTm n :=
  towerFrobInvData three (num 32) fourSitePolyLen (cyclotomic5Seq fourSitePolyLen)
    (num 8) four T S₂ (four * two)

/-- Concrete degree-`32` monic generator relation `R_γ` for `γ = W + X` modulo `3^8`. -/
def fourSiteGammaRelation (S T S₂ : PTm n) : PTm n :=
  powerBasisRelation towerFrobInvBody three fourSiteModulus (num 32) fourSiteRelation S
    (fourSiteGamma S) (fourSiteFrobInvData T S₂) (num 8)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem four_site_num_facts :
    Γ ⊢[PRAAx]
      le one (num 8 : PTm n) ⋏
      le two (num 32 : PTm n) ⋏
      (num 8 : PTm n) * four ≐ num 32 ⋏
      lt (succ (num 32)) (fourSitePolyLen : PTm n) ⋏
      lt (four : PTm n) fourSitePolyLen ⋏
      le (num 8 : PTm n) (pw three (four * two)) := by
  have h1_8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := OrderTactics.one_le_num (k := 8) (by omega)
  have h2_32 : Γ ⊢[PRAAx] le two (num 32 : PTm n) :=
    OrderTactics.num_le_num (a := 2) (b := 32) (by omega)
  have h8_4 : Γ ⊢[PRAAx] (num 8 : PTm n) * four ≐ num 32 := by
    apply deriveNat; ipra_simps; norm_num
  have h33_eq : Γ ⊢[PRAAx] (num 33 : PTm n) ≐ succ (num 32) := by
    apply deriveNat; ipra_simps; norm_num
  have hsize : Γ ⊢[PRAAx] lt (succ (num 32)) (fourSitePolyLen : PTm n) :=
    lt_congr h33_eq (.eqRefl _) (OrderTactics.num_le_num (a := 34) (b := 34) (by omega))
  have h4_eq : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ four := by apply deriveNat; ipra_simps; norm_num
  have h4_34 : Γ ⊢[PRAAx] lt (four : PTm n) fourSitePolyLen :=
    lt_congr h4_eq (.eqRefl _) (OrderTactics.num_le_num (a := 5) (b := 34) (by omega))
  have h42_eq : Γ ⊢[PRAAx] (four : PTm n) * two ≐ num 8 := by
    apply deriveNat; ipra_simps; norm_num
  have h8_le : Γ ⊢[PRAAx] le (num 8 : PTm n) (pw three (four * two)) :=
    le_congr (.eqRefl _)
      ((congrAp2 powF h42_eq (.eqRefl three)).eqTrans four_site_3_pow_8).eqSymm
      (le_trans (OrderTactics.num_le_num (a := 8) (b := 81) (by omega))
        (le_congr (Common.mul_one_right _) (.eqRefl _)
          (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))
  exact .andI h1_8 (.andI h2_32 (.andI h8_4 (.andI hsize (.andI h4_34 h8_le))))

/-- Unlike the uniformizer `X = Φ₅(Y)` (which satisfies `X^8 = 3 • U₀`), the power-basis generator
`γ = W + X` satisfies `γ^8 ≠ 3 • U₀` (`tests/four_site.py` `test_power_basis`):
modulo `(3, X)`, `3 • U₀ ↦ 0` whereas `γ^8 ↦ w₀^8 = w₀^3 ≠ 0` in `𝔽₃[w₀]/(Φ₅)`. -/
theorem four_site_gamma_pow8_ne_three (S T₀ S₂ : PTm n) :
    Γ ⊢[PRAAx] neg
      (coeffPower fourSiteModulus (num 32) fourSiteRelation S (fourSiteGamma S) (num 8) ≐
        coeffScale fourSiteModulus (num 32) three fourSiteUnitVec) := by
  let q := (fourSiteModulus : PTm n)
  let R := (fourSiteRelation : PTm n)
  let N := (fourSitePolyLen : PTm n)
  let A := cyclotomic5Seq N
  have hf := four_site_num_facts (Γ := Γ)
  have hpkt := four_site_concrete_packet (Γ := Γ) S zero zero T₀ S₂
  have h2p : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have posp : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two h2p
  have ha : Γ ⊢[PRAAx] le two (four : PTm n) :=
    le_trans (le_succ_self two) (le_succ_self three)
  have ha1 : Γ ⊢[PRAAx] le one (four : PTm n) := le_trans Common.one_le_two ha
  have hd : Γ ⊢[PRAAx] dvd three q :=
    dvd_congr_left (pw_one three) (pw_dvd_pw (Common.pos_of_one_le posp) hf.andE₁)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (num 8)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one three).eqSymm h2p) (pw_le_pw_exp posp hf.andE₁)
  have hA1 : Γ ⊢[PRAAx] entry A four ≐ one :=
    monic_word_seq_top three four (num 40) N hf.andE₂.andE₂.andE₂.andE₂.andE₁
  have leadq : Γ ⊢[PRAAx] rem (entry A four) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift four) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))) :=
    monic_word_seq_high_dvd three four (num 40) N q
  have h17 : Γ ⊢[PRAAx] one + num 7 ≐ (num 8 : PTm n) := by apply deriveNat; ipra_simps; norm_num
  let r1 : PTm n := generatorRelation three four (substitutionVector three four N A one (coeffZero three four))
  let w0 : PTm n := basis three four one
  let φ := composeBody projectBody packedEvalBody
  let x1 : PTm n := pairT (pairT three (num 32)) (packedEvalData three four r1 T₀ w0 (num 32))
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ posp
  have data := tower_residue_parameter three q (num 32) four N A (num 8) one (num 7) four S T₀ fourSiteUnitVec
    h2p hq hd hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁ hf.andE₂.andE₂.andE₂.andE₁ ha (one_mul four) h17
    hf.andE₂.andE₂.andE₂.andE₂.andE₁ leadq high
  have hom1 : Γ ⊢[PRAAx] coeffHom φ q (num 32) R S three four r1 T₀ x1 := data.andE₁
  have gen1 : Γ ⊢[PRAAx] inst2 φ (basis q (num 32) one) x1 ≐ w0 := data.andE₂.andE₁
  have hz1 : Γ ⊢[PRAAx] packedEval three four r1 T₀ w0 (succ four) A ≐ coeffZero three four := by
    let z := packedEval three four r1 T₀ w0 (succ four) A
    have hz_red : Γ ⊢[PRAAx] coeffScale three four one z ≐ z :=
      monic_eval_reduced three four r1 T₀ w0 (succ four) A posp
    have hz_one : Γ ⊢[PRAAx] coeffPower three four r1 T₀ z one ≐ z :=
      (coeff_power_succ three four r1 T₀ z zero).eqTrans
        ((mul_pair_congr three four r1 T₀ (coeff_power_zero three four r1 T₀ z) (.eqRefl z)).eqTrans
          ((monic_unit_action three four r1 T₀ z h2p ha1 hr1).eqTrans hz_red))
    exact hz_one.eqSymm.eqTrans data.andE₂.andE₂
  have hX_img : Γ ⊢[PRAAx] inst2 φ (fourSiteUniformizer S) x1 ≐ coeffZero three four :=
    (coeff_map_packed_eval φ q (num 32) R S three four r1 T₀ x1
      (basis q (num 32) one) (succ four) A posq posp hom1).eqTrans
      ((packed_eval_point_congr three four r1 T₀ (succ four) A gen1).eqTrans hz1)
  have h5_eq : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := .eqRefl _
  have sepk : Γ ⊢[PRAAx] coeffMul three four r1 T₀
      (packedDeriv three four r1 T₀ w0 (succ four) A)
      (packedEval three four r1 T₀ w0 four cyclotomic5SepSeq) ≐ coeffUnit three four r1 T₀ :=
    cyclotomic5_separable N T₀ hf.andE₂.andE₂.andE₂.andE₂.andE₁
  have hFrob := cyclotomic5_frobenius_pow N T₀ two hf.andE₂.andE₂.andE₂.andE₂.andE₁
  have h1_le : Γ ⊢[PRAAx] le one (pw three (four * two)) := le_trans hf.andE₁ hf.andE₂.andE₂.andE₂.andE₂.andE₂
  have hW_img : Γ ⊢[PRAAx] inst2 φ (fourSiteW S) x1 ≐ w0 :=
    (tower_root_residue_unit three (num 8) (num 32) four N A (num 8) one (num 7) four S T₀ T₀
      fourSiteUnitVec fourSiteUnitVec S₂ cyclotomic5SepSeq (four * two)
      prime_three hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁ hf.andE₂.andE₂.andE₂.andE₁
      ha (one_mul four) (le_refl one) h17 ha hf.andE₂.andE₂.andE₂.andE₂.andE₁
      hA1 high hpkt.andE₂.andE₂ sepk h1_le hFrob).eqTrans hFrob
  have hw0_red : Γ ⊢[PRAAx] coeffScale three four one w0 ≐ w0 :=
    generator_reduced three four r1 T₀ h2p ha hr1
  have hγ_img : Γ ⊢[PRAAx] inst2 φ (fourSiteGamma S) x1 ≐ w0 :=
    (coeff_map_add φ q (num 32) R S three four r1 T₀ x1 (fourSiteW S) (fourSiteUniformizer S) hom1).eqTrans
      ((sum_congr three four hW_img hX_img).eqTrans (coeff_add_zero_of_red three four w0 posp hw0_red))
  have hpow8_img : Γ ⊢[PRAAx]
      inst2 φ (coeffPower q (num 32) R S (fourSiteGamma S) (num 8)) x1 ≐
      coeffPower three four r1 T₀ w0 (num 8) :=
    (coeff_map_power φ q (num 32) R S three four r1 T₀ x1 (fourSiteGamma S) (num 8) hom1).eqTrans
      (coeff_power_congr three four r1 T₀ hγ_img (.eqRefl (num 8)))
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have h3_img : Γ ⊢[PRAAx] inst2 φ (coeffScale q (num 32) three fourSiteUnitVec) x1 ≐
      coeffZero three four :=
    (coeff_map_scale_of_hom φ q (num 32) R S three four r1 T₀ x1 three fourSiteUnitVec
      hq (le_trans Common.one_le_two hf.andE₂.andE₁) hpkt.andE₁ h2p ha1 hr1 hom1).eqTrans
      (ModularCoefficients.coeff_scale_dvd three four three _ posp (dvd_self' (Common.pos_of_one_le posp)))
  have hr1_eq_res : Γ ⊢[PRAAx] r1 ≐ generatorRelation three four (residueVector three four A) :=
    generatorRelation_one_eq_residue three four N A h2p ha (le_of_lt hf.andE₂.andE₂.andE₂.andE₂.andE₁)
  have hpow5_r1 : Γ ⊢[PRAAx] coeffPower three four r1 T₀ w0 (num 5) ≐ coeffUnit three four r1 T₀ := by
    ipra_rw [hr1_eq_res] using [subst_coeffPower, subst_coeffUnit]
    exact cyclotomic5_pow5 N T₀ hf.andE₂.andE₂.andE₂.andE₂.andE₁
  have h82_52 : Γ ⊢[PRAAx] (num 8 : PTm n) + two ≐ num 5 * two := by
    apply deriveNat; ipra_simps; norm_num
  have hw10_unit : Γ ⊢[PRAAx]
      coeffMul three four r1 T₀ (coeffPower three four r1 T₀ w0 (num 8))
        (coeffPower three four r1 T₀ w0 two) ≐
      basis three four zero :=
    (coeff_power_add three four r1 T₀ w0 (num 8) two h2p ha1 hr1).eqSymm.eqTrans
      ((coeff_power_congr three four r1 T₀ (.eqRefl w0) h82_52).eqTrans
        ((coeff_power_mul three four r1 T₀ w0 (num 5) two h2p ha1 hr1).eqTrans
          ((coeff_power_congr three four r1 T₀ hpow5_r1 (.eqRefl two)).eqTrans
            ((coeff_power_succ three four r1 T₀ (coeffUnit three four r1 T₀) one).eqTrans
              ((mul_pair_congr three four r1 T₀
                ((coeff_power_succ three four r1 T₀ _ zero).eqTrans
                  ((mul_pair_congr three four r1 T₀ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans
                    (unit_square three four r1 T₀ h2p ha1 hr1)))
                (.eqRefl _)).eqTrans
                ((unit_square three four r1 T₀ h2p ha1 hr1).eqTrans
                  (MonicCoefficients.unit_basis three four r1 T₀ h2p ha1 hr1)))))))
  refine .impI ?_
  let Δ : List (Fm PTm n) :=
    (coeffPower q (num 32) R S (fourSiteGamma S) (num 8) ≐ coeffScale q (num 32) three fourSiteUnitVec) :: Γ
  have hw8_zero : Δ ⊢[PRAAx] coeffPower three four r1 T₀ w0 (num 8) ≐ coeffZero three four :=
    hpow8_img.wk.eqSymm.eqTrans ((congrInst2 φ Prf.hyp0 (.eqRefl x1)).eqTrans h3_img.wk)
  have hbas_eq_zero : Δ ⊢[PRAAx] basis three four zero ≐ coeffZero three four :=
    hw10_unit.wk.eqSymm.eqTrans
      ((mul_pair_congr three four r1 T₀ hw8_zero (.eqRefl _)).eqTrans
        (empty_left_product three four r1 T₀ _))
  have h04 : Δ ⊢[PRAAx] lt zero (four : PTm n) := lt_of_lt_of_le (le_refl one) ha1.wk
  have hent1 : Δ ⊢[PRAAx] entry (basis three four zero) zero ≐ one :=
    (basis_at three four zero zero h2p.wk h04).eqTrans (eqb_of_eq (.eqRefl zero))
  have hent0 : Δ ⊢[PRAAx] entry (coeffZero three four) zero ≐ zero := by
    have hz := entry_congr (Γ := Δ)
      (coeff_scale_zero (Γ := Δ) three four (coeffZero three four) posp.wk).eqSymm (.eqRefl zero)
    rw [CoordinateCoefficients.coordinate_scale] at hz
    exact hz.eqTrans ((scalar_vector_at three four zero (coeffZero three four) zero h04).eqTrans
      ((congrAp2 remF (zero_mul _) (.eqRefl three)).eqTrans (rem_zero three)))
  exact succ_ne_zero (hent1.eqSymm.eqTrans ((entry_congr hbas_eq_zero (.eqRefl zero)).eqTrans hent0))

/-- **Concrete Unconditional Four-Site `γ`-Power-Basis Isomorphism (`tests/four_site.py`
`test_power_basis`)**:
`γ = fourSiteW S + fourSiteUniformizer S` generates `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)` as a degree-`32`
power basis with relation `fourSiteGammaRelation S T S₂`, recovering `W`, `X`, `X_alt^8 = 3 • U_alt`,
and `Φ(X_alt^j) = X^j` for all `j` with zero free hypotheses. -/
theorem four_site_gamma_power_basis_iso (S_alt S T T₀ S₂ : PTm n) :
    let q := fourSiteModulus
    let R := fourSiteRelation
    let z₀ := fourSiteFrobInvData T S₂
    let R_γ := fourSiteGammaRelation S T S₂
    let fwdData := packedEvalData q (num 32) R S (fourSiteGamma S) (num 32)
    let bwdData := padicLiftParam three q (num 32) R S (fourSiteGamma S) z₀ (num 8)
    let W_alt := inst2 (padicLiftBody towerFrobInvBody) (fourSiteW S) bwdData
    let X_alt := inst2 (padicLiftBody towerFrobInvBody) (fourSiteUniformizer S) bwdData
    let U0_alt := inst2 (padicLiftBody towerFrobInvBody) fourSiteUnitVec bwdData
    Γ ⊢[PRAAx]
      lt R_γ (pw q (num 32)) ⋏
      coeffHom packedEvalBody q (num 32) R_γ S_alt q (num 32) R S fwdData ⋏
      coeffHom (padicLiftBody towerFrobInvBody) q (num 32) R S q (num 32) R_γ S_alt bwdData ⋏
      inst2 packedEvalBody (basis q (num 32) one) fwdData ≐ fourSiteGamma S ⋏
      inst2 packedEvalBody W_alt fwdData ≐ fourSiteW S ⋏
      inst2 packedEvalBody X_alt fwdData ≐ fourSiteUniformizer S ⋏
      coeffPower q (num 32) R_γ S_alt X_alt (num 8) ≐ coeffScale q (num 32) three U0_alt ⋏
      Fm.all (inst2 packedEvalBody
        (coeffPower (Syn.shift q) (Syn.shift (num 32)) (Syn.shift R_γ) (Syn.shift S_alt)
          (Syn.shift X_alt) (var 0)) (Syn.shift fwdData) ≐
        coeffPower (Syn.shift q) (Syn.shift (num 32)) (Syn.shift R) (Syn.shift S)
          (Syn.shift (fourSiteUniformizer S)) (var 0)) := by
  have hf := four_site_num_facts (Γ := Γ)
  have hpkt := four_site_concrete_packet (Γ := Γ) S zero zero T₀ S₂
  have ha : Γ ⊢[PRAAx] le two (four : PTm n) :=
    le_trans (le_succ_self two) (le_succ_self three)
  exact tower_gamma_power_basis_iso three (num 8) (num 32) fourSitePolyLen
    (cyclotomic5Seq fourSitePolyLen) (num 8) four S_alt S T T₀
    fourSiteUnitVec fourSiteUnitVec S₂ cyclotomic5SepSeq (four * two)
    prime_three hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁ hf.andE₂.andE₂.andE₂.andE₁
    hf.andE₁ ha
    (monic_word_seq_top three four (num 40) fourSitePolyLen hf.andE₂.andE₂.andE₂.andE₂.andE₁)
    (monic_word_seq_high_dvd three four (num 40) fourSitePolyLen fourSiteModulus)
    hpkt.andE₂.andE₂
    (cyclotomic5_separable fourSitePolyLen T₀ hf.andE₂.andE₂.andE₂.andE₂.andE₁)
    hf.andE₂.andE₂.andE₂.andE₂.andE₂
    (cyclotomic5_frobenius_pow fourSitePolyLen T₀ two hf.andE₂.andE₂.andE₂.andE₂.andE₁)

/-- **Unconditional Single-Generator `γ`-Power-Basis All-35-Word Read Theorem**:
Transports the entire concrete four-site product jet `fourSiteConcreteJet S_tower` into the
single-generator `γ`-power-basis monic presentation `(3^8, 32, fourSiteGammaRelation S_tower T S₂, S_alt)`
with **only** `word four four j four` as hypothesis (zero free inverse, table, or root hypotheses). -/
theorem four_site_gamma_power_basis_all35_read
    (S_alt S_tower T S₂ j l : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    let q := fourSiteModulus
    let z₀ := fourSiteFrobInvData T S₂
    let R_γ := fourSiteGammaRelation S_tower T S₂
    let bwdData := padicLiftParam three q (num 32) fourSiteRelation S_tower (fourSiteGamma S_tower) z₀ (num 8)
    let X_alt := inst2 (padicLiftBody towerFrobInvBody) (fourSiteUniformizer S_tower) bwdData
    let V_alt := inst2 (padicLiftBody towerFrobInvBody) fourSiteUnitVec bwdData
    let Y_alt := jetMap (padicLiftBody towerFrobInvBody) (wordLength four four) bwdData
      (fourSiteConcreteJet S_tower)
    Γ ⊢[PRAAx]
      integral three (multiply (natCode q) (fourSiteTarget j)) ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_γ S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar three four (num 32) R_γ S_alt (fourSiteTarget j)) l ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_γ S_alt X_alt V_alt Y_alt j zero ≐
        select (fourSiteEdge j) zero c4374 := by
  intro q z₀ R_γ bwdData X_alt V_alt Y_alt
  have hf := four_site_num_facts (Γ := Γ)
  have hpkt := four_site_concrete_packet (Γ := Γ) S_tower zero zero zero S₂
  have ha : Γ ⊢[PRAAx] le two (four : PTm n) :=
    le_trans (le_succ_self two) (le_succ_self three)
  have h2p : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have posp : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd three q :=
    dvd_congr_left (pw_one three) (pw_dvd_pw (Common.pos_of_one_le posp) hf.andE₁)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (num 8)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one three).eqSymm h2p) (pw_le_pw_exp posp hf.andE₁)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hinv := tower_frob_inv_right_and_left_inv three (num 8) (num 32) fourSitePolyLen
    (cyclotomic5Seq fourSitePolyLen) (num 8) four S_tower T zero
    fourSiteUnitVec fourSiteUnitVec S₂ cyclotomic5SepSeq (four * two)
    prime_three hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁ hf.andE₂.andE₂.andE₂.andE₁
    hf.andE₁ ha
    (monic_word_seq_top three four (num 40) fourSitePolyLen hf.andE₂.andE₂.andE₂.andE₂.andE₁)
    (monic_word_seq_high_dvd three four (num 40) fourSitePolyLen fourSiteModulus)
    hpkt.andE₂.andE₂
    (cyclotomic5_separable fourSitePolyLen zero hf.andE₂.andE₂.andE₂.andE₂.andE₁)
    hf.andE₂.andE₂.andE₂.andE₂.andE₂
    (cyclotomic5_frobenius_pow fourSitePolyLen zero two hf.andE₂.andE₂.andE₂.andE₂.andE₁)
  have hrel := power_basis_relation_spec towerFrobInvBody three q (num 32) S_alt
    fourSiteRelation S_tower (fourSiteGamma S_tower) z₀ (num 8)
    posp hq hd hdvd hf.andE₂.andE₁ hpkt.andE₁ hinv.andE₁
  exact four_site_concrete_monic_iso_all35_read towerFrobInvBody R_γ S_alt S_tower
    (fourSiteGamma S_tower) z₀ j l
    hrel.andE₁ hrel.andE₂.andE₂ hinv.andE₁ hinv.andE₂
    (tower_frob_inv_kernel_pres three (num 32) fourSitePolyLen (cyclotomic5Seq fourSitePolyLen)
      (num 8) four T S₂ (four * two) posp)
    hw

end FourSiteGammaPowerBasis

end LeanProofs.IPRA.Algebra.FiniteSeries
