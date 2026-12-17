import IPRADerivations.Algebra.FiniteSeries.TowerPowerBasis
import IPRADerivations.Algebra.FiniteSeries.SourceMap
import IPRADerivations.Algebra.FiniteSeries.NormalizedWordRead
import IPRADerivations.Algebra.FiniteSeries.RationalDegreeFactor
import IPRADerivations.Algebra.FiniteSeries.WordLow

/-! # Generic Word-Table, Cleared-Scalar, and Monic-Presentation Read Transport

Transports word tables, lowness predicates (`wordLow`), perturbed exponential sources
(`perturbedWordSource`), cleared scalar packets (`clearedScalar`), coordinatewise
`WordRead.normalizedRead` equalities, and two-sided `monic_presentation_iso` bridges
along arbitrary coefficient-algebra homomorphisms (`coeffHom`), with zero `GRH` imports
and zero rational canonical-equality axioms:

- `coeff_map_word_table`, `coeff_map_word_low`, `coeff_map_perturbed_word_source`
- `coeff_map_cleared_scalar`
- `coeff_scale_one_eq_of_entries`, `normalized_vector_of_entries`
- `coeff_map_normalized_vector`, `coeff_map_normalized_read_of_cleared`
- `coeff_map_normalized_read_scalar_zero`
- `monic_presentation_iso_normalized_read`
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply select_zero subst_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue subst_scalarResidue)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Generic perturbed word source `W · exp(B + X^I · Ew)` at double precision `q = p^(d+d)`. -/
def perturbedWordSource [Coefficients] (p d L F R S X I W B Ew : PTm n) : PTm n :=
  let q := pw p (d + d)
  let M := wordLength d L
  extendedSource p d L F R S X (wordTable d L q F W)
    (jetAdd q F M (wordTable d L q F B)
      (jetAct q F R S M (coeffPower q F R S X I) (wordTable d L q F Ew)))

private theorem subst_perturbedWordSource {m : ℕ} (σ : Fin n → PTm m) [Coefficients]
    (p d L F R S X I W B Ew : PTm n) :
    Syn.subst σ (perturbedWordSource p d L F R S X I W B Ew) =
      perturbedWordSource (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ L) (Syn.subst σ F)
        (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ X) (Syn.subst σ I)
        (Syn.subst σ W) (Syn.subst σ B) (Syn.subst σ Ew) := by
  simp [perturbedWordSource, extendedSource, subst_jetMul, subst_jetExponential, subst_jetAdd,
    subst_jetAct, subst_coeffPower, subst_wordTable, subst_wordLength, pw, quo]

section HomTransport

variable [Coefficients]

/-- Any `coeffHom` preserves `wordTable` entrywise on word addresses and maps gaps to zero. -/
theorem coeff_map_word_table (φ : PTm 2) (q F R S q' F' R' S' x d U W : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ (wordLength d U) x (wordTable d U q F W) ≐
      wordTable d U q' F' (jetMap φ (wordBlock d U) x W) := by
  refine sequence_congr_bounded (jetMapBody φ) wordTableBody (wordLength d U)
    (pairT x (wordTable d U q F W))
    (wordTableData d U q' F' (jetMap φ (wordBlock d U) x W)) ?_
  ipra_enter [hi] with [hom] using
    [subst_coeffHom, subst_wordLength, subst_pairT, subst_wordTable, subst_wordTableData,
     subst_jetMap, subst_wordBlock]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, q'1 := q', F'1 := F', x1 := x, d1 := d,
    U1 := U, W1 := W]
  change Δ ⊢[PRAAx] inst2 (jetMapBody φ) i (pairT x1 (wordTable d1 U1 q1 F1 W1)) ≐
    inst2 wordTableBody i (wordTableData d1 U1 q'1 F'1 (jetMap φ (wordBlock d1 U1) x1 W1))
  have hlhs0 : Δ ⊢[PRAAx] inst2 (jetMapBody φ) i (pairT x1 (wordTable d1 U1 q1 F1 W1)) ≐
      inst2 φ (entry (wordTable d1 U1 q1 F1 W1) i) x1 :=
    jet_map_body φ x1 (wordTable d1 U1 q1 F1 W1) i
  have hrhs0 : Δ ⊢[PRAAx] inst2 wordTableBody i
        (wordTableData d1 U1 q'1 F'1 (jetMap φ (wordBlock d1 U1) x1 W1)) ≐
      entry (wordTable d1 U1 q'1 F'1 (jetMap φ (wordBlock d1 U1) x1 W1)) i :=
    (sequence_decode wordTableBody hi).eqSymm
  refine hlhs0.eqTrans (Prf.eqTrans ?_ hrhs0.eqSymm)
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d1 U1)) zero) as [hw, hmiss]
      with [hi, hom]
  · have hrem := (div_mod_at (word_block_pos d1 U1) (x := i) (Γ := (inst2 wordMask i (pairT d1 U1) ≐ zero) :: Δ)).andE₂
    have hL := congrInst2 φ (word_table_hit d1 U1 q1 F1 W1 i hi hw) (.eqRefl x1)
    have hR := word_table_hit d1 U1 q'1 F'1 (jetMap φ (wordBlock d1 U1) x1 W1) i hi hw
    have hmap := jet_map_at φ (wordBlock d1 U1) x1 W1 (rem i (wordBlock d1 U1)) hrem
    exact hL.eqTrans (hmap.eqSymm.eqTrans hR.eqSymm)
  · have hL0 := (word_table_at d1 U1 q1 F1 W1 i hi).eqTrans (select_zero _ _ _ (eqb_of_ne hmiss))
    have hL := (congrInst2 φ hL0 (.eqRefl x1)).eqTrans hom.andE₁
    have hR := (word_table_at d1 U1 q'1 F'1 (jetMap φ (wordBlock d1 U1) x1 W1) i hi).eqTrans
      (select_zero _ _ _ (eqb_of_ne hmiss))
    exact hL.eqTrans hR.eqSymm

/-- Any `coeffHom` preserves `wordLow` on raw coefficient tables. -/
theorem coeff_map_word_low (φ : PTm 2) (q F R S q' F' R' S' x d U W r : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (low : Γ ⊢[PRAAx] wordLow d U q F W r) :
    Γ ⊢[PRAAx] wordLow d U q' F' (jetMap φ (wordBlock d U) x W) r := by
  unfold wordLow
  ipra_enter [he, hw, hk, hr] with [hom, low] using
    [subst_coeffHom, subst_wordLow, subst_wordBlock, subst_wordDegree, subst_word,
     subst_jetMap, subst_coeffZero]
  refine (jet_map_at φ _ _ _ _ he).eqTrans ?_
  exact (congrInst2 φ (word_low_at _ _ _ _ _ _ _ _ low hw hk hr) (.eqRefl _)).eqTrans hom.andE₁

/-- Any modular `coeffHom` at `q = p^(d+d)` transports `perturbedWordSource` componentwise. -/
theorem coeff_map_perturbed_word_source [ModularCoefficients]
    (φ : PTm 2) (p d L F R S F' R' S' x X I W B Ew : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p (d + d)))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p (d + d)) F R S (pw p (d + d)) F' R' S' x) :
    Γ ⊢[PRAAx]
      jetMap φ (wordLength d L) x (perturbedWordSource p d L F R S X I W B Ew) ≐
      perturbedWordSource p d L F' R' S' (inst2 φ X x) I
        (jetMap φ (wordBlock d L) x W) (jetMap φ (wordBlock d L) x B)
        (jetMap φ (wordBlock d L) x Ew) := by
  let q := pw p (d + d)
  let N := wordLength d L
  let expSrc := jetAdd q F N (wordTable d L q F B)
    (jetAct q F R S N (coeffPower q F R S X I) (wordTable d L q F Ew))
  let expTgt := jetAdd q F' N (wordTable d L q F' (jetMap φ (wordBlock d L) x B))
    (jetAct q F' R' S' N (coeffPower q F' R' S' (inst2 φ X x) I)
      (wordTable d L q F' (jetMap φ (wordBlock d L) x Ew)))
  have hB : Γ ⊢[PRAAx] jetMap φ N x (wordTable d L q F B) ≐
      wordTable d L q F' (jetMap φ (wordBlock d L) x B) :=
    coeff_map_word_table φ q F R S q F' R' S' x d L B hom
  have hEw : Γ ⊢[PRAAx] jetMap φ N x (wordTable d L q F Ew) ≐
      wordTable d L q F' (jetMap φ (wordBlock d L) x Ew) :=
    coeff_map_word_table φ q F R S q F' R' S' x d L Ew hom
  have hW : Γ ⊢[PRAAx] jetMap φ N x (wordTable d L q F W) ≐
      wordTable d L q F' (jetMap φ (wordBlock d L) x W) :=
    coeff_map_word_table φ q F R S q F' R' S' x d L W hom
  have hpow : Γ ⊢[PRAAx] inst2 φ (coeffPower q F R S X I) x ≐
      coeffPower q F' R' S' (inst2 φ X x) I :=
    coeff_map_power φ q F R S q F' R' S' x X I hom
  have hact : Γ ⊢[PRAAx] jetMap φ N x (jetAct q F R S N (coeffPower q F R S X I) (wordTable d L q F Ew)) ≐
      jetAct q F' R' S' N (coeffPower q F' R' S' (inst2 φ X x) I)
        (wordTable d L q F' (jetMap φ (wordBlock d L) x Ew)) :=
    (jet_map_act φ q F R S q F' R' S' x N (coeffPower q F R S X I) (wordTable d L q F Ew) hom).eqTrans
      (jet_act_congr q F' R' S' N hpow hEw)
  have hexp : Γ ⊢[PRAAx] jetMap φ N x expSrc ≐ expTgt :=
    (jet_map_add φ q F R S q F' R' S' x N (wordTable d L q F B) _ hom).eqTrans
      (jet_add_congr q F' N hB hact)
  have hsrc := jet_map_source φ p d L F R S F' R' S' x X (wordTable d L q F W) expSrc expTgt hq hom hexp
  dsimp only [perturbedWordSource, extendedSource]
  exact hsrc.eqTrans (jet_mul_congr q F' R' S' N hW (.eqRefl _))

end HomTransport

section ClearedScalarAndExtensionality

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

/-- Any `coeffHom` between modular monic coordinate algebras preserves `clearedScalar`. -/
theorem coeff_map_cleared_scalar
    (φ : PTm 2) (p d F R S F' R' S' x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw (pw p (d + d)) F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p (d + d)) F R S (pw p (d + d)) F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (clearedScalar p d F R S y) x ≐ clearedScalar p d F' R' S' y := by
  letI : UnitalCoefficients :=
    ⟨fun q₀ F₀ R₀ S₀ A hq₀ hF₀ hR₀ => MonicCoefficients.monic_unit_action q₀ F₀ R₀ S₀ A hq₀ hF₀ hR₀⟩
  let q := pw p (d + d)
  let c := scalarResidue p (d + d) (multiply (natCode q) y)
  have hscale := coeff_map_scale_of_hom φ q F R S q F' R' S' x c
    (coeffUnit q F R S) hq hF hR hq hF' hR' hom
  exact hscale.eqTrans (scalar_right_congr q F' c hom.andE₂.andE₁)

omit [ModularCoefficients] [MonicCoefficients] in
private theorem coeff_sum_eq_of_entries (q F N A B : PTm n)
    (hN : Γ ⊢[PRAAx] le N F)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx]
      coeffSum basisSumBody q F N (pairT q (pairT F A)) ≐
      coeffSum basisSumBody q F N (pairT q (pairT F B)) := by
  ipra_induct_upto N using [subst_coeffSum, subst_pairT]
  · exact (coeff_sum_zero basisSumBody q F (pairT q (pairT F A))).eqTrans
      (coeff_sum_zero basisSumBody q F (pairT q (pairT F B))).eqSymm
  · ipra_step [ih, hi] with [hN] using [subst_coeffSum, subst_pairT]
    refine (coeff_sum_succ basisSumBody _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (coeff_sum_succ basisSumBody _ _ _ _).eqSymm)
    refine sum_congr _ _ ih ?_
    refine (MonicCoefficients.coordinate_basis_at _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (MonicCoefficients.coordinate_basis_at _ _ _ _).eqSymm)
    ipra_rw [hall.allOpen.wk2.impE (lt_of_lt_of_le hi hN)] using [subst_coeffScale]

omit [ModularCoefficients] [MonicCoefficients] in
/-- Extensionality at scalar `one` from entrywise agreement below `F`. -/
theorem coeff_scale_one_eq_of_entries (q F A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] coeffScale q F one A ≐ coeffScale q F one B :=
  (MonicCoefficients.coordinate_basis_sum q F A hq).eqSymm.eqTrans
    ((coeff_sum_eq_of_entries q F F A B (le_refl F) hall).eqTrans
      (MonicCoefficients.coordinate_basis_sum q F B hq))

omit [ModularCoefficients] [MonicCoefficients] in
/-- Lift entrywise normalized read agreement with `clearedScalar` below width `F` to equality of the
full normalized product vector. -/
theorem normalized_vector_of_entries (p D d L F R S X V Y j y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
        (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (Syn.shift V)
        (Syn.shift Y) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y (wordIndex d L j d)) ≐
      clearedScalar p d F R S y := by
  intro q
  have pos : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq
  have hall' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (coeffMul q F R S (degreeFactor q F R S X V D d)
        (entry Y (wordIndex d L j d)))) (var 0) ≐
      entry (Syn.shift (clearedScalar p d F R S y)) (var 0)) := by
    dsimp only [WordRead.normalizedRead, clearedScalar] at hall ⊢
    simpa [q, Syn.shift, subst_degreeFactor, subst_wordIndex, subst_scalarResidue,
      subst_multiply, subst_natCode, pw] using hall
  have hscale := coeff_scale_one_eq_of_entries q F
    (coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y (wordIndex d L j d)))
    (clearedScalar p d F R S y) hq hall'
  have hlhs :=
    (one_product q F R S (degreeFactor q F R S X V D d) (entry Y (wordIndex d L j d)) pos).eqSymm
  have hrhs : Γ ⊢[PRAAx] coeffScale q F one (clearedScalar p d F R S y) ≐ clearedScalar p d F R S y := by
    dsimp only [clearedScalar]
    have hmul :=
      scale_mul q F one (scalarResidue p (d + d) (multiply (natCode q) y)) (coeffUnit q F R S) pos
    refine hmul.eqTrans ?_
    ipra_rw [one_mul _] using [subst_coeffScale]
  exact hlhs.eqTrans (hscale.eqTrans hrhs)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Apply a coefficient homomorphism `φ` directly to the unprojected normalized word vector at word `j`. -/
theorem coeff_map_normalized_vector
    (φ : PTm 2) (p D d L F R S F' R' S' x X V Y Y' j : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p (d + d)) F R S (pw p (d + d)) F' R' S' x)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hY : Γ ⊢[PRAAx] jetMap φ (wordLength d L) x Y ≐ Y') :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      inst2 φ (coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y (wordIndex d L j d))) x ≐
      coeffMul q F' R' S' (degreeFactor q F' R' S' (inst2 φ X x) (inst2 φ V x) D d)
        (entry Y' (wordIndex d L j d)) := by
  intro q
  have hi : Γ ⊢[PRAAx] lt (wordIndex d L j d) (wordLength d L) :=
    word_index_lt d L j d w (le_refl d)
  have hdeg := map_degree_factor φ q F R S F' R' S' x X V D d hom
  have hent : Γ ⊢[PRAAx]
      inst2 φ (entry Y (wordIndex d L j d)) x ≐ entry Y' (wordIndex d L j d) :=
    (jet_map_at φ (wordLength d L) x Y (wordIndex d L j d) hi).eqSymm.eqTrans
      (entry_congr hY (.eqRefl _))
  exact (coeff_map_mul φ q F R S q F' R' S' x _ _ hom).eqTrans
    (mul_pair_congr q F' R' S' hdeg hent)

/-- Transport entrywise `WordRead.normalizedRead = clearedScalar` agreement below width `F` across
any `coeffHom`, yielding full vector agreement and coordinatewise equality at arbitrary `l`. -/
theorem coeff_map_normalized_read_of_cleared
    (φ : PTm 2) (p D d L F R S F' R' S' x X V Y Y' j l y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw (pw p (d + d)) F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p (d + d)) F R S (pw p (d + d)) F' R' S' x)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hY : Γ ⊢[PRAAx] jetMap φ (wordLength d L) x Y ≐ Y')
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
        (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (Syn.shift V)
        (Syn.shift Y) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      coeffMul q F' R' S' (degreeFactor q F' R' S' (inst2 φ X x) (inst2 φ V x) D d)
        (entry Y' (wordIndex d L j d)) ≐ clearedScalar p d F' R' S' y ⋏
      WordRead.normalizedRead p D d L F' R' S' (inst2 φ X x) (inst2 φ V x) Y' j l ≐
        entry (clearedScalar p d F' R' S' y) l := by
  intro q
  have hvec_src := normalized_vector_of_entries p D d L F R S X V Y j y hq hall
  have hvec_map := coeff_map_normalized_vector φ p D d L F R S F' R' S' x X V Y Y' j hom w hY
  have hcs := coeff_map_cleared_scalar φ p d F R S F' R' S' x y hq hF hR hF' hR' hom
  have hvec_tgt : Γ ⊢[PRAAx]
      coeffMul q F' R' S' (degreeFactor q F' R' S' (inst2 φ X x) (inst2 φ V x) D d)
        (entry Y' (wordIndex d L j d)) ≐ clearedScalar p d F' R' S' y :=
    hvec_map.eqSymm.eqTrans ((congrInst2 φ hvec_src (.eqRefl x)).eqTrans hcs)
  exact .andI hvec_tgt (entry_congr hvec_tgt (.eqRefl l))

omit [ModularCoefficients] in
private theorem cleared_scalar_zero_entry (p d F R S y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F)) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx] entry (clearedScalar p d F R S y) zero ≐
      rem (scalarResidue p (d + d) (multiply (natCode q) y)) q := by
  intro q
  let c := scalarResidue p (d + d) (multiply (natCode q) y)
  have h0F : Γ ⊢[PRAAx] lt zero F := lt_of_lt_of_le (le_refl one) hF
  have hunit : Γ ⊢[PRAAx] coeffUnit q F R S ≐ basis q F zero :=
    MonicCoefficients.unit_basis q F R S hq hF hR
  have hb0 : Γ ⊢[PRAAx] entry (basis q F zero) zero ≐ one :=
    (basis_at q F zero zero hq h0F).eqTrans (eqb_of_eq (.eqRefl zero))
  have hcs : Γ ⊢[PRAAx]
      entry (clearedScalar p d F R S y) zero ≐
      entry (coeffScale q F c (basis q F zero)) zero :=
    entry_congr (scalar_right_congr q F c hunit) (.eqRefl zero)
  have hsv : Γ ⊢[PRAAx] entry (coeffScale q F c (basis q F zero)) zero ≐ rem (c * entry (basis q F zero) zero) q := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at q F c (basis q F zero) zero h0F
  exact hcs.eqTrans (hsv.eqTrans
    (congrAp2 remF ((congrMul (.eqRefl c) hb0).eqTrans ((mul_comm c one).eqTrans (one_mul c))) (.eqRefl q)))

/-- Coordinate-`0` invariance of `WordRead.normalizedRead` under `coeffHom` when matched with
`clearedScalar`. -/
theorem coeff_map_normalized_read_scalar_zero
    (φ : PTm 2) (p D d L F R S F' R' S' x X V Y Y' j y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw (pw p (d + d)) F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p (d + d)) F R S (pw p (d + d)) F' R' S' x)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hY : Γ ⊢[PRAAx] jetMap φ (wordLength d L) x Y ≐ Y')
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
        (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (Syn.shift V)
        (Syn.shift Y) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F' R' S' (inst2 φ X x) (inst2 φ V x) Y' j zero ≐
        rem (scalarResidue p (d + d) (multiply (natCode q) y)) q ⋏
      WordRead.normalizedRead p D d L F' R' S' (inst2 φ X x) (inst2 φ V x) Y' j zero ≐
        WordRead.normalizedRead p D d L F R S X V Y j zero := by
  intro q
  have hread := coeff_map_normalized_read_of_cleared φ p D d L F R S F' R' S' x X V Y Y' j zero y
    hq hF hR hF' hR' hom w hY hall
  have htgt0 : Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F' R' S' (inst2 φ X x) (inst2 φ V x) Y' j zero ≐
        rem (scalarResidue p (d + d) (multiply (natCode q) y)) q :=
    hread.andE₂.eqTrans (cleared_scalar_zero_entry p d F' R' S' y hq hF' hR')
  have h0F : Γ ⊢[PRAAx] lt zero F := lt_of_lt_of_le (le_refl one) hF
  have hall0 : Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R S X V Y j zero ≐
        entry (clearedScalar p d F R S y) zero := by
    have hspec := hall.allE zero
    dsimp only [WordRead.normalizedRead, clearedScalar] at hspec ⊢
    simp [subst_degreeFactor, subst_wordIndex, subst_scalarResidue, subst_multiply, subst_natCode,
      pw] at hspec
    exact hspec.impE h0F
  have hsrc0 : Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R S X V Y j zero ≐
        rem (scalarResidue p (d + d) (multiply (natCode q) y)) q :=
    hall0.eqTrans (cleared_scalar_zero_entry p d F R S y hq hF hR)
  exact .andI htgt0 (htgt0.eqTrans hsrc0.eqSymm)

/-- Transport cleared normalized word reads across any two-sided `monic_presentation_iso`
`(q, F, R_alt, S_alt) ↔ (q, F, R_tower, S_tower)` at `q = p^(d+d)`. -/
theorem monic_presentation_iso_normalized_read (Ψ₀ : PTm 2)
    (p D d L F R_alt S_alt R_tower S_tower X_to z₀ X_tower V_tower Y_tower
      X_alt V_alt Y_alt j l y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F)
    (hR : Γ ⊢[PRAAx] lt R_alt (pw (pw p (d + d)) F))
    (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p (d + d)) F))
    (root : Γ ⊢[PRAAx]
      packedEval (pw p (d + d)) F R_tower S_tower X_to F
        (coeffPower (pw p (d + d)) F R_alt S_alt (basis (pw p (d + d)) F one) F) ≐
      coeffPower (pw p (d + d)) F R_tower S_tower X_to F)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p (pw p (d + d)) F R_tower S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p (pw p (d + d)) F R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hX : Γ ⊢[PRAAx]
      inst2 (padicLiftBody Ψ₀) X_tower (padicLiftParam p (pw p (d + d)) F R_tower S_tower X_to z₀ (d + d)) ≐
      X_alt)
    (hV : Γ ⊢[PRAAx]
      inst2 (padicLiftBody Ψ₀) V_tower (padicLiftParam p (pw p (d + d)) F R_tower S_tower X_to z₀ (d + d)) ≐
      V_alt)
    (hY : Γ ⊢[PRAAx]
      jetMap (padicLiftBody Ψ₀) (wordLength d L)
        (padicLiftParam p (pw p (d + d)) F R_tower S_tower X_to z₀ (d + d)) Y_tower ≐
      Y_alt)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
        (Syn.shift F) (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift X_tower)
        (Syn.shift V_tower) (Syn.shift Y_tower) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
        (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      coeffMul q F R_alt S_alt (degreeFactor q F R_alt S_alt X_alt V_alt D d)
        (entry Y_alt (wordIndex d L j d)) ≐ clearedScalar p d F R_alt S_alt y ⋏
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar p d F R_alt S_alt y) l ⋏
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j zero ≐
        rem (scalarResidue p (d + d) (multiply (natCode q) y)) q ⋏
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j zero ≐
        WordRead.normalizedRead p D d L F R_tower S_tower X_tower V_tower Y_tower j zero := by
  intro q
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd1 (le_add_right d d)
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd_dvd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hF1 := le_trans Common.one_le_two hF
  have hiso := monic_presentation_iso Ψ₀ p q F R_alt S_alt R_tower S_tower X_to z₀ (d + d)
    hp hk hq hd_dvd hdvd hdvd hF hR hr root hright hleft hzero
  have hbwd := hiso.andE₂.andE₁
  let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ (d + d)
  have hread := coeff_map_normalized_read_of_cleared (padicLiftBody Ψ₀) p D d L F R_tower S_tower
    F R_alt S_alt bwdData X_tower V_tower Y_tower Y_alt j l y hq hF1 hr hF1 hR hbwd w hY hall
  have hzero_read := coeff_map_normalized_read_scalar_zero (padicLiftBody Ψ₀) p D d L F R_tower S_tower
    F R_alt S_alt bwdData X_tower V_tower Y_tower Y_alt j y hq hF1 hr hF1 hR hbwd w hY hall
  have hdeg : Γ ⊢[PRAAx]
      degreeFactor q F R_alt S_alt (inst2 (padicLiftBody Ψ₀) X_tower bwdData)
        (inst2 (padicLiftBody Ψ₀) V_tower bwdData) D d ≐
      degreeFactor q F R_alt S_alt X_alt V_alt D d := by
    ipra_rw [hX, hV] using [subst_degreeFactor]
  have hvec_congr : Γ ⊢[PRAAx]
      coeffMul q F R_alt S_alt (degreeFactor q F R_alt S_alt X_alt V_alt D d)
        (entry Y_alt (wordIndex d L j d)) ≐
      coeffMul q F R_alt S_alt (degreeFactor q F R_alt S_alt (inst2 (padicLiftBody Ψ₀) X_tower bwdData)
        (inst2 (padicLiftBody Ψ₀) V_tower bwdData) D d) (entry Y_alt (wordIndex d L j d)) :=
    mul_pair_congr q F R_alt S_alt hdeg.eqSymm (.eqRefl _)
  have hvec_alt := hvec_congr.eqTrans hread.andE₁
  have hl_alt : Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar p d F R_alt S_alt y) l :=
    entry_congr hvec_alt (.eqRefl l)
  have h0_alt : Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j zero ≐
        WordRead.normalizedRead p D d L F R_alt S_alt
          (inst2 (padicLiftBody Ψ₀) X_tower bwdData)
          (inst2 (padicLiftBody Ψ₀) V_tower bwdData) Y_alt j zero :=
    entry_congr hvec_congr (.eqRefl zero)
  exact .andI hvec_alt (.andI hl_alt (.andI
    (h0_alt.eqTrans hzero_read.andE₁) (h0_alt.eqTrans hzero_read.andE₂)))

end ClearedScalarAndExtensionality

#print axioms coeff_map_word_table
#print axioms coeff_map_word_low
#print axioms coeff_map_perturbed_word_source
#print axioms coeff_map_cleared_scalar
#print axioms coeff_scale_one_eq_of_entries
#print axioms normalized_vector_of_entries
#print axioms coeff_map_normalized_vector
#print axioms coeff_map_normalized_read_of_cleared
#print axioms coeff_map_normalized_read_scalar_zero
#print axioms monic_presentation_iso_normalized_read

end LeanProofs.IPRA.Algebra.FiniteSeries
