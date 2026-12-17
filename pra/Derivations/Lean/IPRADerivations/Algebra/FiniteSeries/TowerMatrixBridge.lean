import IPRADerivations.Algebra.FiniteSeries.TowerModuleBasis
import IPRADerivations.Algebra.FiniteSeries.TowerFourierContract
import IPRADerivations.Algebra.FiniteSeries.RationalDegreeFactor

/-! # Matrix Coefficient Mapping, Hom-Form Sums, and Tower-to-Target Bridges

General `Algebra/FiniteSeries` bridges connecting the ramified tower library
(`TowerResidueSquare`, `TowerFourierContract`, `TowerModuleBasis`) with
matrix-indexed gap series, weighted form sums, residue-field Fourier frames,
and cleared rational targets (`clearedScalar`), with zero `GRH` imports:

- **Section 1 (`HomMatrix`)**: entrywise application `mappedMatrix φ x r d Λ`
  of any binary program `φ : PTm 2` with parameter `x` to an `r × d` matrix `Λ`,
  and scaled residue comparison (`mapped_matrix_scale_eq`).
- **Section 2 (`HomFormSum`)**: general `coeffHom` transport of weighted
  linear-form equations (`homFormInput`, `homFormInputs`, `hom_form_sum`) into
  `gapFamily` at arbitrary variable length `t` and variable table `Z`.
- **Section 3 (`TowerSeparationAndTargets`)**: residue-field-to-`𝒜̄` separation
  lift (`tower_residue_separated_powers`, `tower_residue_separated_powers_sub`),
  general-unit `E`-matrix residue compatibility (`tower_residue_coeff_from_E_unit`,
  `tower_embedded_matrix_residue_unit`), and tower cleared-scalar bridges
  (`tower_scaled_entry_target`, `tower_block_coefficient_target`,
  `tower_cleared_scalar_from_E`, `tower_cleared_scalar_retract`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open MonicCoefficients (monic_unit_action)

section HomMatrix

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Binary program applying `φ (row[i]) x` along a row. -/
def mappedRowBody (φ : PTm 2) : PTm 2 :=
  inst2 φ (entry (fstT (var 1)) (var 0)) (sndT (var 1))

/-- Apply `fun v => inst2 φ v x` entrywise to the first `d` entries of `row`. -/
def mappedRow (φ : PTm 2) (x d row : PTm n) : PTm n :=
  sequence (mappedRowBody φ) d (pairT row x)
ipra_subst mappedRow [subst_sequence]

/-- Binary program applying `mappedRow φ x d (Λ[i])` across rows `i < r`. -/
def mappedMatrixBody (φ : PTm 2) : PTm 2 :=
  mappedRow φ (fstT (sndT (var 1))) (sndT (sndT (var 1))) (entry (fstT (var 1)) (var 0))

/-- Apply `fun v => inst2 φ v x` entrywise to an `r × d` matrix `Λ`. -/
def mappedMatrix (φ : PTm 2) (x r d Λ : PTm n) : PTm n :=
  sequence (mappedMatrixBody φ) r (pairT Λ (pairT x d))
ipra_subst mappedMatrix [subst_sequence]

theorem mapped_row_at (φ : PTm 2) (x d row j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (mappedRow φ x d row) j ≐ inst2 φ (entry row j) x := by
  refine (sequence_decode (mappedRowBody φ) hj).eqTrans ?_
  have hrew : inst2 (mappedRowBody φ) j (pairT row x) =
      inst2 φ (entry (fstT (pairT row x)) j) (sndT (pairT row x)) := by
    simp only [mappedRowBody, inst2, Syn.subst_subst]
    congr 1
    funext idx
    fin_cases idx <;> simp [subst_entry, subst_fstT, subst_sndT]
  rw [hrew]
  exact congrInst2 φ (entry_congr (fst_pair row x) (.eqRefl j)) (snd_pair row x)

theorem mapped_matrix_at (φ : PTm 2) (x r d Λ i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry (mappedMatrix φ x r d Λ) i) j ≐
      inst2 φ (entry (entry Λ i) j) x := by
  have hrow : Γ ⊢[PRAAx] entry (mappedMatrix φ x r d Λ) i ≐
      mappedRow φ x d (entry Λ i) := by
    refine (sequence_decode (mappedMatrixBody φ) hi).eqTrans ?_
    ipra_eval [mappedMatrixBody, subst_mappedRow, subst_entry]
  exact (entry_congr hrow (.eqRefl j)).eqTrans (mapped_row_at φ x d (entry Λ i) j hj)

/-- Every `(i, j)` entry (`i < r, j < d`) of `mappedMatrix φ x r d Λ` equals
`inst2 φ (entry (entry Λ i) j) x`, hence agrees after `coeffScale p G 1`. -/
theorem mapped_matrix_scale_eq [Coefficients] (φ : PTm 2) (p G x r d Λ : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift d)) ⟶
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (inst2 φ (entry (entry (Syn.shift (Syn.shift Λ)) (var 1)) (var 0))
            (Syn.shift (Syn.shift x))) ≐
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (entry (entry (Syn.shift (Syn.shift (mappedMatrix φ x r d Λ))) (var 1)) (var 0)))) := by
  ipra_enter [hi] using [subst_coeffScale, subst_inst2, subst_entry, subst_mappedMatrix,
    Syn.subst_shift, Syn.shift_subst]
  ipra_enter [hj] with [hi] using [subst_coeffScale, subst_inst2, subst_entry, subst_mappedMatrix,
    Syn.subst_shift, Syn.shift_subst]
  change _ ⊢[PRAAx] coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one _ ≐ _
  refine scalar_right_congr _ _ one ?_
  exact (mapped_matrix_at φ (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift r))
    (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift Λ)) (var 1) (var 0) hi hj).eqSymm

end HomMatrix

section HomFormSum

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Specification of one weighted form input under a general coefficient homomorphism `φ`:
support on packed words, initial vanishing, and image `φ` matching `gapSeries` on `linearForm`
of length `t` at variable table `Z`. -/
def homFormInput (φ : PTm 2) (q F p G rI T x d L t M Z E Λ r h A : PTm n) : Fm PTm n :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q F N A ⋏
    jetVanish q F N A (wordBlock d L * two) ⋏
    (jetMap φ N x A ≐ gapSeries p G rI T N (linearForm p G rI T N t (entry M h) Z) E Λ r d)
omit [Coefficients] in
ipra_subst homFormInput [subst_jetSupport, subst_jetVanish, subst_jetMap, subst_gapSeries,
  subst_wordLength, subst_wordBlock, subst_linearForm, subst_entry]

/-- Universal family of `H` form inputs mapped under a general coefficient homomorphism `φ`. -/
def homFormInputs (φ f : PTm 2) (q F p G rI T x d L t M Z E Λ r H y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    homFormInput φ (Syn.shift q) (Syn.shift F) (Syn.shift p) (Syn.shift G) (Syn.shift rI)
      (Syn.shift T) (Syn.shift x) (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift M)
      (Syn.shift Z) (Syn.shift E) (Syn.shift Λ) (Syn.shift r) (var 0)
      (inst2 f (var 0) (Syn.shift y)))
omit [Coefficients] in
ipra_subst homFormInputs [subst_homFormInput, subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem hom_form_inputs_at (φ f : PTm 2) (q F p G rI T x d L t M Z E Λ r H y h : PTm n)
    (inputs : Γ ⊢[PRAAx] homFormInputs φ f q F p G rI T x d L t M Z E Λ r H y)
    (hh : Γ ⊢[PRAAx] lt h H) :
    Γ ⊢[PRAAx] homFormInput φ q F p G rI T x d L t M Z E Λ r h (inst2 f h y) := by
  have h' := Prf.allE h inputs
  simp only [Fm.subst_imp, subst_homFormInput, subst_lt, subst_inst2,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact h'.impE hh

/-- Sum `H` weighted form inputs in `(q, F)` and transport their sum along a general
coefficient homomorphism `φ : (q, F, R, S) → (p, G, rI, T)` into `gapFamily`. -/
theorem hom_form_sum [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ f : PTm 2) (q F R S p G rI T x d L t M Z E Λ r W H y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p) (hG : Γ ⊢[PRAAx] le one G) (hrI : Γ ⊢[PRAAx] lt rI (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p G rI T x)
    (inputs : Γ ⊢[PRAAx] homFormInputs φ f q F p G rI T x d L t M Z E Λ r H y) :
    let N := wordLength d L
    let A := weightedSum f q F N H W y
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N A ⋏
      jetVanish q F N A (wordBlock d L * two) ⋏
      (jetAdd q F N (jetZero q F N) A ≐ A) ⋏
      (jetMap φ N x A ≐ gapFamily p G rI T N t M Z E Λ r d W H) := by
  intro N A
  have posq := le_trans Common.one_le_two hq
  refine Prf.andI (weighted_sum_support wordMask f (pairT d L) q F N H W y ?_) ?_
  · unfold N
    ipra_enter [hh] with [inputs] using [subst_wordLength, Syn.subst_shift, Syn.shift_subst]
    exact (hom_form_inputs_at φ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) inputs hh).andE₁
  refine Prf.andI (weighted_sum_vanish f q F N H W y (wordBlock d L * two) ?_) ?_
  · unfold N
    ipra_enter [hh] with [inputs] using [subst_wordLength, subst_wordBlock, Syn.subst_shift, Syn.shift_subst]
    exact (hom_form_inputs_at φ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) inputs hh).andE₂.andE₁
  refine Prf.andI (weighted_sum_normalized f q F N H W y posq) ?_
  refine jet_map_weighted_sum φ f formSeriesBody q F R S p G rI T x N H W y
    (familyData p G rI T N t M Z E Λ r d)
    hq hF hR hp hG hrI hom ?_
  unfold N
  ipra_enter [hh] with [inputs] using [subst_familyData, subst_wordLength,
    subst_inst2, Syn.subst_shift, Syn.shift_subst]
  have inp := hom_form_inputs_at φ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) inputs hh
  exact inp.andE₂.andE₂.eqTrans (form_series_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm

end HomFormSum

section TowerSeparationAndTargets

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem le_succ_of_mul_bound_7f {I a G N : PTm n}
    (hI : Γ ⊢[PRAAx] le one I) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (sizeG : Γ ⊢[PRAAx] lt (succ G) N) :
    (Γ ⊢[PRAAx] lt a N) ∧ (Γ ⊢[PRAAx] le (succ a) N) := by
  have haG : Γ ⊢[PRAAx] le a G := le_congr (one_mul a) hGI (Common.mul_le_mul hI (le_refl a))
  have haN1 : Γ ⊢[PRAAx] le (succ a) N := le_of_lt (lt_of_le_of_lt (Common.succ_le_succ haG) sizeG)
  exact ⟨lt_of_le_of_lt haG (lt_of_le_of_lt (le_succ_self G) sizeG), haN1⟩

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem lt_a_of_mul_bound_7f {D a F N : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) :
    Γ ⊢[PRAAx] lt a N := by
  have haF : Γ ⊢[PRAAx] le a F := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  exact lt_of_le_of_lt haF (lt_of_le_of_lt (le_succ_self F) size)

omit [PackedMonicCoefficients] in
/-- Lift `separatedPowers` from the residue field `k = (ℤ/p)[ȳ]/(f₀(ȳ))` (relation
`residueVector p a A`) into `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` (`G = I·a`, `1 ≤ I ≤ p^m`). -/
theorem tower_residue_separated_powers
    (p G N A I a T S₀ m_frob H Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    let Z_I := packedEval p G rI T wI a Z_k
    Γ ⊢[PRAAx] separatedPowers p G rI T Z_I H := by
  intro rI wI Z_I
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have ⟨haN, haN1⟩ := le_succ_of_mul_bound_7f hI hGI sizeG
  have leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (congrAp2 remF hA1 (.eqRefl p)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posp) h2p).andE₂
  have hAp := scalar_image_vanish p p G N A a posp posp selfp highp
  have topp := scalar_image_top p p G rI T N A a h2p posp selfp hG1 hrI haN leadp
  have hom_inc := residue_inclusion p G N A I a T S₀ m_frob hp hG hGI sizeG ha haN1 hAp topp hA1 hm
  have sep_body := map_separated_powers packedEvalBody p a _ S₀ p G rI T
    (packedEvalData p G rI T wI a) Z_k H hom_inc rootk
  have hZ : Γ ⊢[PRAAx] inst2 packedEvalBody Z_k (packedEvalData p G rI T wI a) ≐ Z_I :=
    monic_eval_at p G rI T wI a Z_k
  ipra_rw [hZ] at sep_body using [subst_separatedPowers]
  exact sep_body

omit [PackedMonicCoefficients] in
/-- Variant of `tower_residue_separated_powers` taking `rootk` with the `I = 1`
`substitutionVector` relation `generatorRelation p a (substitutionVector p a N A 1 0)`. -/
theorem tower_residue_separated_powers_sub
    (p G N A I a T S₀ m_frob H Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (rootk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    let Z_I := packedEval p G rI T wI a Z_k
    Γ ⊢[PRAAx] separatedPowers p G rI T Z_I H := by
  have ⟨haN, _⟩ := le_succ_of_mul_bound_7f hI hGI sizeG
  have hr_eq := generatorRelation_one_eq_residue p a N A hp.andE₁ ha (le_of_lt haN)
  have rootk' : Γ ⊢[PRAAx] separatedPowers p a (generatorRelation p a (residueVector p a A)) S₀ Z_k H := by
    ipra_rw [hr_eq] at rootk using [subst_separatedPowers]
    exact rootk
  exact tower_residue_separated_powers p G N A I a T S₀ m_frob H Z_k
    hp hG hGI hI sizeG ha hA1 highp hm rootk'

/-- General-unit version of `TowerFourierContract.tower_residue_coeff_from_E`:
coefficients embedded from `E = (ℤ/q)[w]/(f₀)` at the Hensel root `W` in
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` reduce modulo `(p, X^I)` to their
`residue_inclusion` images in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`. -/
theorem tower_residue_coeff_from_E_unit
    (p k F G N A D I E a S T T₀ U0 V S₂ s m_frob Λ_raw : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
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
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m_frob) ≐ basis p a one)
    (i j : PTm n) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (packedEval q F R S W a (entry (entry Λ_raw i) j)) xI ≐
      packedEval p G rI T wI a (entry (entry Λ_raw i) j) :=
  tower_inclusion_residue_square_unit p k F G N A D I E a S T T₀ U0 V S₂ s m_frob
    (entry (entry Λ_raw i) j) hp hk hF hFD size hG hGI hI hIE ha haN hA1 high inv sepk hm hFrob

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem embedded_entry_compat
    (q F R S W p G rI T wI xI a r d Λ_raw i j : PTm n)
    (posq : Γ ⊢[PRAAx] le one q) (posp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI)
    (rW : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W xI ≐ wI)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] coeffScale p G one
        (inst2 (composeBody projectBody packedEvalBody)
          (entry (entry (mappedMatrix packedEvalBody (packedEvalData q F R S W a) r d Λ_raw) i) j) xI) ≐
      coeffScale p G one
        (entry (entry (mappedMatrix packedEvalBody (packedEvalData p G rI T wI a) r d Λ_raw) i) j) := by
  have h1 := mapped_matrix_at packedEvalBody (packedEvalData q F R S W a) r d Λ_raw i j hi hj
  have h2 := monic_eval_at (Γ := Γ) q F R S W a (entry (entry Λ_raw i) j)
  have h3 := (coeff_map_packed_eval (composeBody projectBody packedEvalBody) q F R S
    p G rI T xI W a (entry (entry Λ_raw i) j) posq posp hom).eqTrans
    (packed_eval_point_congr p G rI T a (entry (entry Λ_raw i) j) rW)
  have h4 := monic_eval_at (Γ := Γ) p G rI T wI a (entry (entry Λ_raw i) j)
  have h5 := mapped_matrix_at packedEvalBody (packedEvalData p G rI T wI a) r d Λ_raw i j hi hj
  have entry_eq : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
      (entry (entry (mappedMatrix packedEvalBody (packedEvalData q F R S W a) r d Λ_raw) i) j) xI ≐
      entry (entry (mappedMatrix packedEvalBody (packedEvalData p G rI T wI a) r d Λ_raw) i) j :=
    (congrInst2 (composeBody projectBody packedEvalBody) (h1.eqTrans h2) (.eqRefl xI)).eqTrans
      (h3.eqTrans (h4.eqSymm.eqTrans h5.eqSymm))
  exact scalar_right_congr p G one entry_eq

omit [MonicCoefficients] [PackedMonicCoefficients] in
private theorem embedded_matrix_loop
    (q F R S W p G rI T wI xI a r d Λ_raw : PTm n)
    (posq : Γ ⊢[PRAAx] le one q) (posp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI)
    (rW : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W xI ≐ wI) :
    let Λ := mappedMatrix packedEvalBody (packedEvalData q F R S W a) r d Λ_raw
    let Λ_bar := mappedMatrix packedEvalBody (packedEvalData p G rI T wI a) r d Λ_raw
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift d)) ⟶
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (inst2 (composeBody projectBody packedEvalBody)
            (entry (entry (Syn.shift (Syn.shift Λ)) (var 1)) (var 0)) (Syn.shift (Syn.shift xI))) ≐
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (entry (entry (Syn.shift (Syn.shift Λ_bar)) (var 1)) (var 0)))) := by
  ipra_enter [hi] with [posq, posp, hom, rW] using [subst_coeffScale, subst_inst2, subst_entry,
    subst_coeffHom, subst_packedEvalData, subst_mappedMatrix, Syn.subst_shift, Syn.shift_subst]
  ipra_enter [hj] with [hi, posq, posp, hom, rW] using [subst_coeffScale, subst_inst2, subst_entry,
    subst_coeffHom, subst_packedEvalData, subst_mappedMatrix, Syn.subst_shift, Syn.shift_subst]
  change _ ⊢[PRAAx] coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one _ ≐ _
  exact embedded_entry_compat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    posq posp hom rW hi hj

/-- Matrix compatibility between the Hensel-embedded `E`-matrix in `𝒜'` and the
`residue_inclusion`-embedded `E`-matrix in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`. -/
theorem tower_embedded_matrix_residue_unit
    (p k F G N A D I E a S T T₀ U0 V S₂ s m_frob r d Λ_raw : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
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
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m_frob) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    let Λ := mappedMatrix packedEvalBody (packedEvalData q F R S W a) r d Λ_raw
    let Λ_bar := mappedMatrix packedEvalBody (packedEvalData p G rI T wI a) r d Λ_raw
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift d)) ⟶
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (inst2 (composeBody projectBody packedEvalBody)
            (entry (entry (Syn.shift (Syn.shift Λ)) (var 1)) (var 0)) (Syn.shift (Syn.shift xI))) ≐
        coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) one
          (entry (entry (Syn.shift (Syn.shift Λ_bar)) (var 1)) (var 0)))) := by
  intro q R u0 W rI xI wI Λ Λ_bar
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    h2p hq hd hF hFD size hG hGI hIE haN leadq high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI := data.andE₁
  have rW := tower_root_residue_unit p k F G N A D I E a S T T₀ U0 V S₂ s m_frob
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high inv sepk hm hFrob
  exact embedded_matrix_loop q F R S W p G rI T wI xI a r d Λ_raw posq posp hom rW

omit [PackedMonicCoefficients] in
/-- Combine `tower_packet_spec` with `block_coefficient_target` in the ramified tower packet
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` (`q = p^(d+d)`): proves `integral p (natCode q * y)` and
`degreeFactor q F R S X V D d * blockCoefficient p (d+d) F R S X U0 d t r y = clearedScalar p d F R S y`. -/
theorem tower_block_coefficient_target
    (p F N A D a_deg S U0 V d t r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D)
    (hFD : Γ ⊢[PRAAx] D * a_deg ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hA1 : Γ ⊢[PRAAx] entry A a_deg ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a_deg) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (split : Γ ⊢[PRAAx] d ≐ D * t + r)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d + t))) y))
    (inv :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a_deg) A
    Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      coeffMul q F R S (degreeFactor q F R S X V D d)
        (blockCoefficient p (d + d) F R S X U0 d t r y) ≐ clearedScalar p d F R S y := by
  intro q R X
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have haN : Γ ⊢[PRAAx] lt a_deg N := lt_a_of_mul_bound_7f hD hFD size
  have spec := tower_packet_spec p (d + d) F N A D a_deg S U0 V h2p hk hF hFD size haN hA1 high inv
  exact block_coefficient_target p F R S D X U0 V d t r y hp hq spec.andE₁ spec.andE₂.andE₁ hD split hi
    spec.andE₂.andE₂.andE₁ spec.andE₂.andE₂.andE₂

omit [PackedMonicCoefficients] in
/-- Combine `tower_packet_spec` with `scaled_entry_target` in the ramified tower packet
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` (`q = p^(d+d)`): a `scaledEntry` against `X = f₀(Y)`
gives both `integral p (natCode q * y)` and `degreeFactor q F R S X V D d * c = clearedScalar p d F R S y`. -/
theorem tower_scaled_entry_target
    (p F N A D a_deg S U0 V d y c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D)
    (hFD : Γ ⊢[PRAAx] D * a_deg ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hA1 : Γ ⊢[PRAAx] entry A a_deg ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a_deg) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (hsc :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a_deg) A
      Γ ⊢[PRAAx] scaledEntry p (d + d) F R S X d y c) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a_deg) A
    Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      coeffMul q F R S (degreeFactor q F R S X V D d) c ≐ clearedScalar p d F R S y := by
  intro q R X
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have haN : Γ ⊢[PRAAx] lt a_deg N := lt_a_of_mul_bound_7f hD hFD size
  have spec := tower_packet_spec p (d + d) F N A D a_deg S U0 V h2p hk hF hFD size haN hA1 high inv
  exact scaled_entry_target p F R S D X U0 V d y c hp hq spec.andE₁ spec.andE₂.andE₁ hD hsc
    spec.andE₂.andE₂.andE₁ spec.andE₂.andE₂.andE₂

omit [PackedMonicCoefficients] in
/-- Evaluating the scalar-ring cleared value `clearedScalar p d a R0 S0 y` of `E` under any
`coeffHom packedEvalBody : E → 𝒜'` yields `clearedScalar p d F R S y` in `𝒜'`. -/
theorem tower_cleared_scalar_from_E
    (p d F R S a R0 S0 W y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d)))
    (ha : Γ ⊢[PRAAx] le one a) (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p (d + d)) a R0 S0 (pw p (d + d)) F R S
      (packedEvalData (pw p (d + d)) F R S W a)) :
    Γ ⊢[PRAAx] packedEval (pw p (d + d)) F R S W a (clearedScalar p d a R0 S0 y) ≐
      clearedScalar p d F R S y := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  let q := pw p (d + d)
  let s := LeanProofs.IPRA.Analysis.RationalPrimeDivisibility.scalarResidue p (d + d) (multiply (natCode q) y)
  have h1 : Γ ⊢[PRAAx] packedEval q F R S W a (clearedScalar p d a R0 S0 y) ≐
      inst2 packedEvalBody (coeffScale q a s (coeffUnit q a R0 S0)) (packedEvalData q F R S W a) :=
    (monic_eval_at q F R S W a _).eqSymm
  have h2 := coeff_map_scale_of_hom packedEvalBody q a R0 S0 q F R S
    (packedEvalData q F R S W a) s (coeffUnit q a R0 S0) hq ha hR0 hq hF hR hom
  have h3 := scalar_right_congr q F s hom.andE₂.andE₁
  exact h1.eqTrans (h2.eqTrans h3)

/-- Applying `towerBaseRetract` to `clearedScalar p d F R S y` recovers the base
`E`-target `clearedScalar p d a R0 S0 y`. -/
theorem tower_cleared_scalar_retract
    (p d F N A D a R S R0 S0 S₂ T U0 Y X W C y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p (d + d)) two (weightedRoot (pw p (d + d)) zero zero) S₂ N
      (scalarImage (pw p (d + d)) two N A) a)
    (hR_eq : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p (d + d)) F
      (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p (d + d)) F R S (basis (pw p (d + d)) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p (d + d)) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p (d + d)) F (basis (pw p (d + d)) F one)
      (coeffMul (pw p (d + d)) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p (d + d)) a R0 S0 (pw p (d + d)) F R S
      (packedEvalData (pw p (d + d)) F R S W a))
    (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a)) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx] towerBaseRetract q F R S Y X C N A D a S₂ U0 p (clearedScalar p d F R S y) (d + d) ≐
      clearedScalar p d a R0 S0 y := by
  intro q
  have posp := le_trans Common.one_le_two hp
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR_eq.eqSymm (.eqRefl _) hR₀
  let e := clearedScalar p d a R0 S0 y
  have hev := tower_cleared_scalar_from_E p d F R S a R0 S0 W y hq ha hR0 hF1 hR hom
  have hret := (tower_base_retraction p (d + d) F N A D a R S R0 S0 S₂ T U0 Y X W C
    e (coeffZero q F) (coeffZero q F) (coeffZero q F) zero (coeffZero q a)
    hp hk hF hD ha hFD size haN lead high hG hR_eq hX hY hW root hom).1
  have hcongr : Γ ⊢[PRAAx]
      towerBaseRetract q F R S Y X C N A D a S₂ U0 p (clearedScalar p d F R S y) (d + d) ≐
      towerBaseRetract q F R S Y X C N A D a S₂ U0 p (packedEval q F R S W a e) (d + d) := by
    unfold towerBaseRetract
    refine entry_congr ?_ (.eqRefl zero)
    ipra_rw [hev.eqSymm] using [subst_towerEDigits]
  have hid : Γ ⊢[PRAAx] coeffScale q a one e ≐ e := by
    dsimp only [e, clearedScalar]
    exact (scale_mul q a one _ (coeffUnit q a R0 S0) posq).eqTrans
      (scale_scalar_congr q a (coeffUnit q a R0 S0) (one_mul _))
  exact hcongr.eqTrans (hret.eqTrans hid)

end TowerSeparationAndTargets

#print axioms mapped_row_at
#print axioms mapped_matrix_at
#print axioms mapped_matrix_scale_eq
#print axioms hom_form_sum
#print axioms tower_residue_separated_powers
#print axioms tower_residue_separated_powers_sub
#print axioms tower_residue_coeff_from_E_unit
#print axioms tower_embedded_matrix_residue_unit
#print axioms tower_block_coefficient_target
#print axioms tower_scaled_entry_target
#print axioms tower_cleared_scalar_from_E
#print axioms tower_cleared_scalar_retract

end LeanProofs.IPRA.Algebra.FiniteSeries
