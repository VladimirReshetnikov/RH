import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicFirstBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTags
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ResidueCharacterNormTags

/-! # Degree-2 cyclic extensions, relative norms, and norm-tag congruences

Instantiates `RationalIntegralRepresentation.CyclicFixedAxis`,
`CyclicInclusion`, `RelativeNorm`, and `RelativeNorm.product_congruence`
for both quadratic families over the base rational order
`seedOrderProgram := traceToOrderProgram TraceOrder.seed one`:

1. **Gaussian (`ℤ[i]`)**: `traceToOrderProgram (TraceOrder.binary zero) one`
   with conjugation `(TraceOrder.binary zero).C` and `modFourTag`.
2. **Imaginary quadratic (`𝒪_{-d}`, `d + 1 = 4c`)**:
   `traceToOrderProgram (RationalQuadratic.certificate c d) c`
   with conjugation `RationalQuadratic.conjugation` and `legendreNormTag d`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_commutative multiply_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_multiply_congr rationalEq_multiply_one_right)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection projection_inclusion)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct (matKron matKron_congr_matEq matKron_id
  matKron_read matKron_scale_right)
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat scaleMat_at)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder line_vector)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalSingleBlock (one_by_one)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algStar isRatAlg isRatAlg_leftUnit
  isStarAlg isStarAlg_invol_C regRep regRep_algStar regRep_congr_matEq regRep_scale stdCol
  stdCol_diag stdCol_off)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (at00 at01 column_eq first_line fixed_second)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Base rational order `seedOrderProgram` and general star helpers
-- ============================================================================

/-- The 1-dimensional rational order `ℚ` as an `OrderProgram`. -/
def seedOrderProgram : OrderProgram :=
  traceToOrderProgram TraceOrder.seed one

/-- `seedOrderProgram` carries valid `orderData` over `ℚ`. -/
theorem seed_orderData :
    Γ ⊢[PRAAx] orderData TraceOrder.seed.E TraceOrder.seed.a one one := by
  have T := TraceOrder.Tower.seed (Γ := Γ) one
  have hunit : Γ ⊢[PRAAx] integerRect TraceOrder.seed.a one one :=
    TraceOrder.standard_unit (A := TraceOrder.seed) (le_refl one) rfl
  have hent : Γ ⊢[PRAAx] RationalDeterminantFamily.boundedEntries TraceOrder.seed.E one one one :=
    RationalNegacyclic.basis_entries one
  exact .andI T.field (.andI T.valid.andE₂.andE₂.andE₁ (.andI hunit (.andI hent (le_refl one))))

/-- In any star algebra, conjugation intertwines left regular multiplication. -/
theorem starAlg_respects {E u C h : PTm n} (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] RationalCyclicProduct.respects E C h := by
  unfold RationalCyclicProduct.respects
  ipra_enter [hj] with [hS] using [
    RationalStarAlgebraTraceForm.subst_isStarAlg,
    RationalMatrixAlgebra.subst_matEq,
    RationalMatrixAlgebra.subst_matMul,
    RationalStarAlgebraTraceForm.subst_regRep,
    RationalStarAlgebraTraceForm.subst_stdCol]
  ipra_scope j _ _ shifting [E, u, C, h]
  let v := stdCol h' j
  have hreg := regRep_algStar E' u' C' h' v hS
  have hinv := isStarAlg_invol_C hS
  exact ipra_chain matEq_trans [
    matMul_congr_left C' h' h' h' hreg,
    matMul_assoc C' (matMul (regRep E' h' v) C' h' h' h') C' h' h' h' h',
    matMul_congr_right C' h' h' h' (matMul_assoc (regRep E' h' v) C' C' h' h' h' h'),
    matMul_congr_right C' h' h' h' (matMul_congr_right (regRep E' h' v) h' h' h' hinv),
    matMul_congr_right C' h' h' h' (matMul_id_right (regRep E' h' v) h' h')]

/-- In any star algebra, conjugation has period `two` (`C² = I`). -/
theorem starAlg_period_two {E u C h : PTm n} (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] matEq (RationalCyclicAction.power C h two) (identityMat h) h h := by
  have hp2 : Γ ⊢[PRAAx] RationalCyclicAction.power C h two ≐
      matMul C (matMul C (identityMat h) h h h) h h h := by
    change Γ ⊢[PRAAx] RationalCyclicAction.power C h (succ (succ zero)) ≐ _
    ipra_rw [RationalCyclicAction.power_succ, RationalCyclicAction.power_succ,
      RationalCyclicAction.power_zero]
  exact ipra_chain matEq_trans [
    matEq_of_eq hp2,
    matMul_congr_right C h h h (matMul_id_right C h h),
    isStarAlg_invol_C hS]

private theorem inclusion_two_one_apply (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y two one one)
      (scaleMat (cell Y zero zero) (stdCol two zero) two one) two one := by
  have hmul : Γ ⊢[PRAAx] two * one ≐ two := Common.mul_one_right two
  have hlv : Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y (two * one) one one)
      (matKron (stdCol two zero) Y two one one one) (two * one) one :=
    line_vector (stdCol two zero) Y two one
  have hlv' : Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y two one one)
      (matKron (stdCol two zero) Y two one one one) two one := by
    have h := hlv
    ipra_rw [hmul] at h using [subst_matEq, subst_matMul]
    exact h
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have entry (i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
      Γ ⊢[PRAAx] rationalEq (cell (matKron (stdCol two zero) Y two one one one) i zero)
        (cell (scaleMat (cell Y zero zero) (stdCol two zero) two one) i zero) := by
    have hk := (cell_congr (.eqRefl (matKron (stdCol two zero) Y two one one one))
      (by ipra_ring : Γ ⊢[PRAAx] i ≐ one * i + zero)
      (by ipra_ring : Γ ⊢[PRAAx] (zero : PTm n) ≐ one * zero + zero)).eqTrans
      (matKron_read (stdCol two zero) Y two one one one i zero zero zero hi h0lt1 h0lt1 h0lt1)
    have hs := scaleMat_at (cell Y zero zero) (stdCol two zero) two one i zero hi h0lt1
    exact rationalEq_of_eq (hk.eqTrans ((multiply_commutative _ _).eqTrans hs.eqSymm))
  exact matEq_trans hlv' (column_eq (entry zero h0lt2) (entry one h1lt2))

private theorem firstBlock_unit_two :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) (stdCol one zero) two one one)
      (stdCol two zero) two one := by
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hc : Γ ⊢[PRAAx] cell (stdCol one zero) zero zero ≐ scalarOne :=
    stdCol_diag one zero zero h0lt1 h0lt1 (.eqRefl zero)
  exact ipra_chain matEq_trans [
    inclusion_two_one_apply (stdCol one zero),
    scaleMat_congr_matEq (rationalEq_of_eq hc) (matEq_refl _ _ _),
    scaleMat_one (stdCol two zero) two one]

private theorem seed_regRep_eq (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep TraceOrder.seed.E one Y)
      (scaleMat (cell Y zero zero) (identityMat one) one one) one one := by
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hdec : Γ ⊢[PRAAx] matEq Y (scaleMat (cell Y zero zero) (stdCol one zero) one one) one one :=
    one_by_one (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (scaleMat_at (cell Y zero zero) (stdCol one zero) one one zero zero h0lt1 h0lt1))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_of_eq (stdCol_diag one zero zero h0lt1 h0lt1 (.eqRefl zero))))
        (rationalEq_multiply_one_right (cell Y zero zero)))))
  have halg : Γ ⊢[PRAAx] isRatAlg TraceOrder.seed.E TraceOrder.seed.a one :=
    (TraceOrder.Tower.seed (Γ := Γ) one).valid.andE₂.andE₁.andE₁.andE₁
  exact ipra_chain matEq_trans [
    regRep_congr_matEq hdec,
    regRep_scale (cell Y zero zero) TraceOrder.seed.E one (stdCol one zero),
    scaleMat_congr_matEq (rationalEq_refl _) (isRatAlg_leftUnit halg)]

private theorem firstBlock_regular_two {E : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E (stdCol two zero) two)
    (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E two (matMul (inclusion two one) Y two one one))
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one) two two := by
  have hmul : Γ ⊢[PRAAx] two * one ≐ two := Common.mul_one_right two
  have hl : Γ ⊢[PRAAx] matEq (regRep E two (matMul (inclusion two one) Y two one one))
      (scaleMat (cell Y zero zero) (identityMat two) two two) two two :=
    ipra_chain matEq_trans [
      regRep_congr_matEq (inclusion_two_one_apply Y),
      regRep_scale (cell Y zero zero) E two (stdCol two zero),
      scaleMat_congr_matEq (rationalEq_refl _) (isRatAlg_leftUnit hAlg)]
  have hr_raw : Γ ⊢[PRAAx] matEq
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one)
      (scaleMat (cell Y zero zero) (identityMat (two * one)) (two * one) (two * one))
      (two * one) (two * one) :=
    ipra_chain matEq_trans [
      matKron_congr_matEq (matEq_refl _ _ _) (seed_regRep_eq Y),
      matKron_scale_right (cell Y zero zero) (identityMat two) (identityMat one) two two one one,
      scaleMat_congr_matEq (rationalEq_refl _) (matKron_id two one)]
  have hr : Γ ⊢[PRAAx] matEq
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one)
      (scaleMat (cell Y zero zero) (identityMat two) two two) two two := by
    have h := hr_raw
    ipra_rw [hmul] at h using [subst_matEq, RationalMatrixScaling.subst_scaleMat, subst_identityMat]
    exact h
  exact matEq_trans hl (matEq_symm hr)

private theorem firstBlock_axis_of_second_zero {X : PTm n}
    (hz : Γ ⊢[PRAAx] rationalEq (cell X one zero) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) (matMul (projection two one) X one two one) two one one)
      X two one := by
  let s := cell X zero zero
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (one : PTm n) zero
  have hX : Γ ⊢[PRAAx] matEq X (scaleMat s e₀ two one) two one := first_line hz
  have hunit : Γ ⊢[PRAAx] matEq (matMul (inclusion two one) e₁ two one one) e₀ two one :=
    firstBlock_unit_two
  have hpi : Γ ⊢[PRAAx] matEq (matMul (projection two one) (inclusion two one) one two one)
      (identityMat one) one one :=
    projection_inclusion Common.one_le_two (Common.mul_one_right two).eqSymm
  have hPX : Γ ⊢[PRAAx] matEq (matMul (projection two one) X one two one)
      (scaleMat s e₁ one one) one one :=
    ipra_chain matEq_trans [
      matMul_congr_right (projection two one) one two one hX,
      scaleMat_mul_left s (projection two one) e₀ one two one,
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_congr_right (projection two one) one two one (matEq_symm hunit)),
      scaleMat_congr_matEq (rationalEq_refl s) (matEq_symm (matMul_assoc (projection two one) (inclusion two one) e₁ one two one one)),
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_congr_left e₁ one one one hpi),
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left e₁ one one)]
  exact ipra_chain matEq_trans [
    matMul_congr_right (inclusion two one) two one one hPX,
    scaleMat_mul_left s (inclusion two one) e₁ two one one,
    scaleMat_congr_matEq (rationalEq_refl s) hunit,
    matEq_symm hX]

-- ============================================================================
-- Section 2: Gaussian cyclic extension over `ℚ`
-- ============================================================================

/-- `orderData` for the Gaussian order `TraceOrder.binary zero` at entry bound `one`. -/
theorem binaryZero_orderData :
    let B₀ := TraceOrder.binary (zero : PTm n)
    Γ ⊢[PRAAx] orderData B₀.E B₀.a B₀.dim one := by
  intro B₀
  have hvalid : Γ ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  exact .andI binaryZero_field (.andI hvalid.andE₂.andE₂.andE₁
    (.andI (TraceOrder.standard_unit (A := B₀) hvalid.andE₁ rfl)
      (.andI (RationalNegacyclic.basis_entries (pw two (succ zero))) hvalid.andE₁)))

private theorem binaryZero_axis_prf {X : PTm 1} {Γ : List (Fm PTm 1)}
    (fix : Γ ⊢[PRAAx] matEq
      (matMul (TraceOrder.binary (zero : PTm 1)).C X
        (TraceOrder.binary (zero : PTm 1)).dim (TraceOrder.binary (zero : PTm 1)).dim one)
      X (TraceOrder.binary (zero : PTm 1)).dim one) :
    let p := traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) (matMul (projection two one) X one p.d one) p.d one one)
      X p.d one := by
  intro p
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm 1)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have fix2 : Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two X) X two one := by
    change Γ ⊢[PRAAx] matEq
      (matMul (RationalNegacyclic.conjugation (pw two (succ zero))) X (pw two (succ zero)) (pw two (succ zero)) one)
      X (pw two (succ zero)) one at fix
    ipra_rw [← hp2]; exact fix
  have hax2 := firstBlock_axis_of_second_zero (binaryZero_conj_fixed_second fix2)
  change Γ ⊢[PRAAx] matEq
    (matMul (inclusion two one) (matMul (projection two one) X one (pw two (succ zero)) one) (pw two (succ zero)) one one)
    X (pw two (succ zero)) one
  ipra_rw [hp2]; exact hax2

/-- The Gaussian order `ℤ[i]` is a degree-2 `CyclicFixedAxis` extension of `ℚ`. -/
theorem binaryZero_cyclicFixedAxis (M : PRAModel) (x : M.V) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    CyclicFixedAxis M x p seedOrderProgram B₀.C two := by
  intro B₀ p
  have hp2 : ([] : List (Fm PTm 1)) ⊢[PRAAx] pw two (succ (zero : PTm 1)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have hvalid : ([] : List (Fm PTm 1)) ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  have hS : ([] : List (Fm PTm 1)) ⊢[PRAAx] isStarAlg B₀.E B₀.a B₀.C B₀.dim :=
    RationalNegacyclic.star (pw_one_le Common.one_le_two (succ zero))
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := of_derivation .nil binaryZero_orderData
  have hgen : UnitalTransport M x p p B₀.C := by
    refine ⟨hord, hord, of_derivation .nil hvalid.andE₂.andE₂.andE₂.andE₁, ?_⟩
    exact of_derivation .nil (by
      have h0 : ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq
          (algStar (RationalNegacyclic.conjugation two) two (stdCol two zero)) (stdCol two zero) two one :=
        binaryZero_conj_e0
      change ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq
        (matMul (RationalNegacyclic.conjugation (pw two (succ zero)))
          (stdCol (pw two (succ zero)) zero) (pw two (succ zero)) (pw two (succ zero)) one)
        (stdCol (pw two (succ zero)) zero) (pw two (succ zero)) one
      ipra_rw [hp2]; exact h0)
  refine ⟨hgen, of_derivation .nil seed_orderData, of_derivation .nil Common.one_le_two,
    of_derivation .nil (hp2.eqTrans (Common.mul_one_right two).eqSymm),
    of_derivation .nil (starAlg_respects hS),
    of_derivation .nil (starAlg_period_two hS),
    ?_, ?_, ?_⟩
  · exact of_derivation .nil (by
      change ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq
        (matMul (inclusion two one) (stdCol one zero) (pw two (succ zero)) one one)
        (stdCol (pw two (succ zero)) zero) (pw two (succ zero)) one
      ipra_rw [hp2]; exact firstBlock_unit_two)
  · intro Y
    exact of_derivation .nil (by
      have hAlg2 : ([] : List (Fm PTm 1)) ⊢[PRAAx] isRatAlg (RationalNegacyclic.basis two) (stdCol two zero) two := by
        have h1 : ([] : List (Fm PTm 1)) ⊢[PRAAx]
            isRatAlg (RationalNegacyclic.basis (pw two (succ zero))) (stdCol (pw two (succ zero)) zero)
              (pw two (succ zero)) := hS.andE₁.andE₁
        ipra_rw [hp2] at h1 using [RationalStarAlgebraTraceForm.subst_isRatAlg,
          RationalNegacyclic.subst_basis, RationalStarAlgebraTraceForm.subst_stdCol]
        exact h1
      have hr := firstBlock_regular_two hAlg2 Y
      have hE : ([] : List (Fm PTm 1)) ⊢[PRAAx] B₀.E ≐ RationalNegacyclic.basis two := binaryZero_basis_eq
      change ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq
        (regRep B₀.E (pw two (succ zero)) (matMul (inclusion two one) Y (pw two (succ zero)) one one))
        (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one)
        (pw two (succ zero)) (pw two (succ zero))
      ipra_rw [hp2, hE]; exact hr)
  · intro X _ fix
    ipra_derive [fix]
    exact binaryZero_axis_prf fix

theorem binaryZero_cyclicInclusion (M : PRAModel) (x : M.V) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    CyclicInclusion M x p seedOrderProgram B₀.C (projection two one) (inclusion two one) two :=
  (binaryZero_cyclicFixedAxis M x).included

theorem binaryZero_relativeNorm (M : PRAModel) (x : M.V) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    RelativeNorm M x p.enlarged seedOrderProgram.enlarged
      (cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two) two :=
  (binaryZero_cyclicFixedAxis M x).relativeNorm

/-- Joint mod-4 residue and relative-norm `ProductCongruence` on the Gaussian maximal overorder. -/
theorem binaryZero_normTags_productCongruence (M : PRAModel) (x : M.V) {k : PTm 1}
    (c : ClassPresentations M x
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.e
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.D k)
    (h4 : dvd (two * two) k ∈ theory M x) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    (p.enlarged.normTags seedOrderProgram.enlarged modFourTag ν two k).ProductCongruence M x k :=
  (binaryZero_relativeNorm M x).product_congruence (binaryZero_enlarged_normTag_at_dim M x) c h4

-- ============================================================================
-- Section 3: Imaginary quadratic cyclic extension over `ℚ`
-- ============================================================================

/-- Any imaginary quadratic order `RationalQuadratic.certificate c d` (`d + 1 = 4c`)
is a degree-2 `CyclicFixedAxis` extension of `ℚ`. -/
theorem quadratic_cyclicFixedAxis (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    CyclicFixedAxis M x p seedOrderProgram RationalQuadratic.conjugation two := by
  intro p
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hgen : UnitalTransport M x p p RationalQuadratic.conjugation := by
    refine ⟨hord, hord, ?_, ?_⟩
    · ipra_derive []; exact RationalQuadratic.integer_conjugation
    · ipra_derive []; exact quadratic_conj_e0
  refine ⟨hgen, of_derivation .nil seed_orderData, of_derivation .nil Common.one_le_two,
    of_derivation .nil (Common.mul_one_right two).eqSymm,
    ?_, ?_, ?_, ?_, ?_⟩
  · ipra_derive []; exact starAlg_respects (RationalQuadratic.star c)
  · ipra_derive []; exact starAlg_period_two (RationalQuadratic.star c)
  · ipra_derive []; exact firstBlock_unit_two
  · intro Y
    ipra_derive []
    exact firstBlock_regular_two (RationalQuadratic.star c).andE₁.andE₁ Y
  · intro X _ fix
    ipra_derive [fix]
    have hz := fixed_second (at00 scalarOne scalarOne scalarZero (RationalArithmetic.negative scalarOne))
      (at01 scalarOne scalarOne scalarZero (RationalArithmetic.negative scalarOne)) fix
    exact firstBlock_axis_of_second_zero hz

theorem quadratic_cyclicInclusion (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    CyclicInclusion M x p seedOrderProgram RationalQuadratic.conjugation
      (projection two one) (inclusion two one) two :=
  (quadratic_cyclicFixedAxis M x disc).included

theorem quadratic_relativeNorm (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    RelativeNorm M x p.enlarged seedOrderProgram.enlarged
      (cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
        (projection two one) two) two :=
  (quadratic_cyclicFixedAxis M x disc).relativeNorm

/-- Joint Legendre-symbol and relative-norm `ProductCongruence` on an imaginary quadratic
maximal overorder when `d` is an odd prime with `d + 1 = 4c`. -/
theorem quadratic_normTags_productCongruence (M : PRAModel) (x : M.V) {c d k : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (pres : ClassPresentations M x
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).d
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D k)
    (hdk : dvd d k ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    (p.enlarged.normTags seedOrderProgram.enlarged (legendreNormTag d) ν two k).ProductCongruence M x k :=
  (quadratic_relativeNorm M x disc).product_congruence
    (quadratic_enlarged_normTag M x hd hodd disc) pres hdk

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

