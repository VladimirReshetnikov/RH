import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.IdentityCyclicGenusOne
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RealQuadraticConductorBridge

/-! # Gauss's single-genus theorem for real quadratic `𝒪_d` (`prime d`, `d = 4c + 1`) and all odd primes

Completes the fundamental-discriminant single-genus classification outside `GRH/`
with zero direct or transitive `GRH/` imports:

1. **Section 1 (`realQuadraticOrderProgram`, Galois involution, and `CyclicInclusion`)**:
   - `pos_c_of_prime_modFour_one`: `prime d` and `d = 4c + 1` force `c ≥ 1`.
   - `realQuadraticOrderProgram`: packages `realQuadraticTraceOrder c d` at entry bound `c`.
   - `realQuadratic_orderData`: proves `orderData (realBasis c) (stdCol two zero) two c`.
   - `realQuadratic_conjugation_star`: proves `RationalQuadratic.conjugation` is a
     star-algebra involution on `realBasis c` (`σ(1) = 1`, `σ(ω) = 1 - ω`).
   - `realQuadratic_cyclicFixedAxis`, `realQuadratic_cyclicInclusion`,
     `realQuadratic_relativeNorm`: degree-2 cyclic Galois extension over `seedOrderProgram`.

2. **Section 2 (Indefinite norm identity and `NormTag` for `legendreNormTag d`)**:
   - `realQuadratic_four_mul_norm_cases`: for every integral element `Y = (z₀, z₁)ᵀ`
     of `realBasis c`, with `A = 2 z₀ + z₁` and `N = norm (realBasis c) two Y`,
     either `|A|² = d |z₁|² + 4N` or `d |z₁|² = |A|² + 4N`.
   - `indef_quad_form_rb_one_of_scaled`: both branches force `rb d u = 1` when
     `prime d`, `d = 4c + 1`, `K ≥ 1`, and `gcd d u = 1` (using `minus_one_law`).
   - `realQuadratic_normTag`, `realQuadratic_enlarged_normTag`,
     `realQuadratic_auto_normTags_productCongruence`.

3. **Section 3 (QR flip from `PosSquareWitness`, Gauss's single-genus theorem, and
   unified all-odd-prime theorem)**:
   - `rb_d_one_of_posSquareWitness`: evaluates `W² = d·e` at a degree-1 prime kernel
     over `m > d` to obtain `rb m d = 1`, then flips unconditionally via `qr_equal_left`
     (`par (half d) = 0`) to `rb d m = 1`.
   - `realQuadratic_prime_kernel_zero`.
   - `realQuadratic_tagImage_card_eq_one`, `realQuadratic_all_active_legendre_one`,
     `realQuadratic_zeroLabel_euler_sandwich_one`.
   - `oddPrime_fundamentalQuadratic_singleGenus_and_euler_sandwich_one`: unified
     statement for **every** odd prime `d` (splitting `odd_mod_four_cases`)! -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative subst_negative)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matNeg matNeg_congr_matEq matNeg_at matAdd_at zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (commutes commute_id)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_add_congr rationalEq_add_zero_left rationalEq_multiply_congr
   rationalEq_multiply_one_right rationalEq_multiply_zero_right rationalEq_of_eq
   rationalEq_recode rationalEq_refl rationalEq_symm rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection projection_inclusion)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (scalarOne scalarZero subst_scalarOne subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis integerRect integer_add integer_mul integer_neg)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matKron_id matKron_scale_right)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr identityMat identityMat_diag identityMat_off matEq matEq_of_eq matEq_refl matEq_symm
   matEq_trans matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   matMul_id_right subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right
   scaleMat_one scaleMat_scaleMat subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_right matSub matSub_at matSub_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder line_vector)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (standard_unit)
open LeanProofs.IPRA.Analysis.RationalNegacyclic (integer_standard)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (natCode_inj)
open LeanProofs.IPRA.Analysis.RationalSignedInteger
  (natCode_congr natCode_multiply normalize_one_add normalize_one_congr
   normalize_one_mul signed_square)
open LeanProofs.IPRA.Analysis.RationalSingleBlock (one_by_one)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul algStar colOfMat colOfMat_at isCommRatAlg isRatAlg isRatAlg_leftUnit isStarAlg
   isStarAlgBasis matMul_stdCol regRep regRep_add regRep_congr_matEq regRep_neg
   regRep_scale regRep_stdCol stdCol subst_colOfMat subst_isRatAlg subst_regRep subst_stdCol)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo
  (at00 at01 at10 at11 column_eq columns dot first fixed_second high low of_entries pair second square
   subst_pair subst_square)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd val_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (odd_of_prime_ne_two)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_at sq_search_no_root)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (sign_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (assumptions signBit)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (minus_one_law rb_of_sign_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ReciprocityClasses (qr_equal_left)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (rb_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.UnitInvolution (unit_of_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonProduct (pred_pos)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.BoundedReflection (eq_of_eqb ex_cases ex_intro one_ne_zero)
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)

-- ============================================================================
-- Section 1: `realQuadraticOrderProgram`, Galois involution, and `CyclicInclusion`
-- ============================================================================

section RealQuadraticOrderAndCyclic

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `prime d` and `d = 4c + 1` force `c ≥ 1`. -/
theorem pos_c_of_prime_modFour_one {c d : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] le one c := by
  refine .orE (zero_or_succ c) ?_ ?_
  · let Δ := (c ≐ zero) :: Γ
    have hd1 : Δ ⊢[PRAAx] d ≐ one :=
      disc.wk.eqTrans ((congrAdd (congrMul (.eqRefl (two * two)) Prf.hyp0) (.eqRefl one)).eqTrans (by ipra_ring))
    exact .botE _ (lt_irrefl one _ (lt_congr (.eqRefl one) hd1 (lt_of_lt_of_le (le_refl two) hd.wk.andE₁)))
  · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)

/-- `OrderProgram` for the real quadratic maximal order `𝒪_d = ℤ[(1 + √d)/2]` (`d = 4c + 1`). -/
def realQuadraticOrderProgram (c d : PTm 1) : OrderProgram :=
  traceToOrderProgram (realQuadraticTraceOrder c d) c

/-- Valid `orderData` for `realQuadraticOrderProgram c d` when `prime d` and `d = 4c + 1`. -/
theorem realQuadratic_orderData {c d : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] orderData (realBasis c) (stdCol two zero) two c := by
  have hc : Γ ⊢[PRAAx] le one c := pos_c_of_prime_modFour_one hd disc
  have hv : Γ ⊢[PRAAx] (realQuadraticTraceOrder c d).valid := realQuadratic_valid hc disc
  have hf : Γ ⊢[PRAAx] (realQuadraticTraceOrder c d).field := realQuadratic_field hd disc
  have hu : Γ ⊢[PRAAx] integerRect (stdCol two zero) two one :=
    standard_unit (A := realQuadraticTraceOrder c d) hv.andE₁ rfl
  have he : Γ ⊢[PRAAx] RationalDeterminantFamily.boundedEntries (realBasis c) two two c :=
    realQuadratic_entries hc
  unfold orderData
  exact .andI hf (.andI hv.andE₂.andE₂.andE₁ (.andI hu (.andI he hv.andE₁)))

private def realConjugate (c : PTm n) : PTm n :=
  square scalarOne (negative (natCode c)) (negative scalarOne) scalarZero

private def realScaledNeg (c : PTm n) : PTm n :=
  square (negative (natCode c)) scalarZero scalarZero (negative (natCode c))

private theorem subst_realCompanion_sg {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (realCompanion c) = realCompanion (Syn.subst σ c) := by
  simp only [realCompanion, subst_square, subst_scalarZero, subst_scalarOne, subst_natCode]

private theorem subst_realBasis_sg {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (realBasis c) = realBasis (Syn.subst σ c) := by
  simp only [realBasis, subst_pair, subst_identityMat, subst_realCompanion_sg,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem realCompanion_col_sg (c : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (realCompanion c) zero two) (stdCol two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact columns
    ((at00 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm)

private theorem realBasis_zero_sg (c : PTm n) :
    Γ ⊢[PRAAx] entry (realBasis c) zero ≐ identityMat two := first _ _

private theorem realBasis_one_sg (c : PTm n) :
    Γ ⊢[PRAAx] entry (realBasis c) one ≐ realCompanion c := second _ _

private theorem realConjugate_norm (c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (realConjugate c) (realCompanion c) two two two)
      (realScaledNeg c) two two := by
  unfold realConjugate realCompanion realScaledNeg
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

private theorem realConjugate_commute (c : PTm n) :
    Γ ⊢[PRAAx] commutes (realCompanion c) (realConjugate c) two := by
  refine matEq_trans ?_ (matEq_symm (realConjugate_norm c))
  unfold realCompanion realConjugate realScaledNeg
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

private theorem realConjugate_companion (c : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul RationalQuadratic.conjugation
        (matMul (realCompanion c) RationalQuadratic.conjugation two two two) two two two)
      (realConjugate c) two two := by
  let T := square scalarZero (negative (natCode c)) scalarOne scalarZero
  have middle : Γ ⊢[PRAAx] matEq (matMul (realCompanion c) RationalQuadratic.conjugation two two two)
      T two two := by
    unfold realCompanion RationalQuadratic.conjugation T
    apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode
  refine matEq_trans (matMul_congr_right _ _ _ _ middle) ?_
  unfold T RationalQuadratic.conjugation realConjugate
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

private theorem realRegular_zero (c : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (realBasis c) two (colOfMat RationalQuadratic.conjugation zero two))
      (identityMat two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine RationalTwoByTwo.regular (realCompanion_col_sg c) (commute_id _ _) (columns ?_ ?_)
  · exact (identityMat_diag _ _ _ low low (.eqRefl _)).eqTrans (at00 _ _ _ _).eqSymm
  · exact (identityMat_off _ _ _ high low (Order.ne_symm ne)).eqTrans (at10 _ _ _ _).eqSymm

private theorem realRegular_one (c : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (realBasis c) two (colOfMat RationalQuadratic.conjugation one two))
      (realConjugate c) two two := by
  refine RationalTwoByTwo.regular (realCompanion_col_sg c) (realConjugate_commute c) (columns ?_ ?_)
  · exact (at00 _ _ _ _).eqTrans (at01 _ _ _ _).eqSymm
  · exact (at10 _ _ _ _).eqTrans (at11 _ _ _ _).eqSymm

/-- Galois conjugation `RationalQuadratic.conjugation` (`σ(1) = 1`, `σ(ω) = 1 - ω`) is a
star-algebra involution on `realBasis c` (`ω² - ω - c = 0`). -/
theorem realQuadratic_conjugation_star (c : PTm n) :
    Γ ⊢[PRAAx] isStarAlg (realBasis c) (stdCol two zero) RationalQuadratic.conjugation two := by
  have hAlg : Γ ⊢[PRAAx] isCommRatAlg (realBasis c) (stdCol two zero) two :=
    RationalTwoByTwo.companion_algebra (realCompanion_col_sg c)
  refine .andI hAlg (.andI RationalQuadratic.involution ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] using [subst_matEq, subst_matMul, subst_entry, subst_realBasis_sg,
    RationalQuadratic.subst_conjugation, subst_regRep, subst_colOfMat]
  ipra_scope i sh _
  ipra_rcases bit_of_lt_two hi as l | r
  · ipra_rw [l, realBasis_zero_sg (sh c)] using [subst_matEq, subst_matMul, subst_entry,
      subst_regRep, subst_colOfMat]
    exact matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_left _ _ _))
      (matEq_trans RationalQuadratic.involution (matEq_symm (realRegular_zero _)))
  · ipra_rw [r, realBasis_one_sg (sh c)] using [subst_matEq, subst_matMul, subst_entry,
      subst_regRep, subst_colOfMat]
    exact matEq_trans (realConjugate_companion _) (matEq_symm (realRegular_one _))

private theorem inclusion_two_one_apply_sg (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y two one one)
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (stdCol two zero) two one) two one := by
  have hmul : Γ ⊢[PRAAx] two * one ≐ two := Common.mul_one_right two
  have hlv : Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y (two * one) one one)
      (matKron (stdCol two zero) Y two one one one) (two * one) one :=
    line_vector (stdCol two zero) Y two one
  have hlv' : Γ ⊢[PRAAx] matEq (matMul (inclusion two one) Y two one one)
      (matKron (stdCol two zero) Y two one one one) two one := by
    have h := hlv; ipra_rw [hmul] at h using [subst_matEq, subst_matMul]; exact h
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hcell (i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
      Γ ⊢[PRAAx] RationalArgmin.rationalEq
        (GaussianPolynomialDeterminantTerms.cell (matKron (stdCol two zero) Y two one one one) i zero)
        (GaussianPolynomialDeterminantTerms.cell
          (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (stdCol two zero) two one) i zero) := by
    have hk := (cell_congr
      (.eqRefl (matKron (stdCol two zero) Y two one one one))
      (by ipra_ring : Γ ⊢[PRAAx] i ≐ one * i + zero)
      (by ipra_ring : Γ ⊢[PRAAx] (zero : PTm n) ≐ one * zero + zero)).eqTrans
      (RationalKroneckerProduct.matKron_read (stdCol two zero) Y two one one one i zero zero zero
        hi h0lt1 h0lt1 h0lt1)
    have hs := scaleMat_at (GaussianPolynomialDeterminantTerms.cell Y zero zero) (stdCol two zero)
      two one i zero hi h0lt1
    exact rationalEq_of_eq (hk.eqTrans ((RationalAlgebra.multiply_commutative _ _).eqTrans hs.eqSymm))
  exact matEq_trans hlv' (column_eq (hcell zero h0lt2) (hcell one h1lt2))

private theorem firstBlock_unit_two_sg :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) (stdCol one zero) two one one)
      (stdCol two zero) two one := by
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hc : Γ ⊢[PRAAx] GaussianPolynomialDeterminantTerms.cell (stdCol one zero) zero zero ≐ scalarOne :=
    RationalStarAlgebraTraceForm.stdCol_diag one zero zero h0lt1 h0lt1 (.eqRefl zero)
  exact ipra_chain matEq_trans [
    inclusion_two_one_apply_sg (stdCol one zero),
    scaleMat_congr_matEq (rationalEq_of_eq hc) (matEq_refl _ _ _),
    scaleMat_one (stdCol two zero) two one]

private theorem seed_regRep_eq_sg (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep TraceOrder.seed.E one Y)
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (identityMat one) one one) one one := by
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hdec : Γ ⊢[PRAAx] matEq Y
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (stdCol one zero) one one) one one :=
    one_by_one (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (scaleMat_at (GaussianPolynomialDeterminantTerms.cell Y zero zero)
        (stdCol one zero) one one zero zero h0lt1 h0lt1))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag one zero zero h0lt1 h0lt1 (.eqRefl zero))))
        (rationalEq_multiply_one_right _))))
  have halg : Γ ⊢[PRAAx] isRatAlg TraceOrder.seed.E TraceOrder.seed.a one :=
    (TraceOrder.Tower.seed (Γ := Γ) one).valid.andE₂.andE₁.andE₁.andE₁
  exact ipra_chain matEq_trans [
    regRep_congr_matEq hdec,
    regRep_scale (GaussianPolynomialDeterminantTerms.cell Y zero zero) TraceOrder.seed.E one (stdCol one zero),
    scaleMat_congr_matEq (rationalEq_refl _) (isRatAlg_leftUnit halg)]

private theorem firstBlock_regular_two_sg {E : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E (stdCol two zero) two) (Y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E two (matMul (inclusion two one) Y two one one))
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one) two two := by
  have hmul : Γ ⊢[PRAAx] two * one ≐ two := Common.mul_one_right two
  have hl : Γ ⊢[PRAAx] matEq (regRep E two (matMul (inclusion two one) Y two one one))
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (identityMat two) two two) two two :=
    ipra_chain matEq_trans [
      regRep_congr_matEq (inclusion_two_one_apply_sg Y),
      regRep_scale (GaussianPolynomialDeterminantTerms.cell Y zero zero) E two (stdCol two zero),
      scaleMat_congr_matEq (rationalEq_refl _) (isRatAlg_leftUnit hAlg)]
  have hr_raw : Γ ⊢[PRAAx] matEq
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one)
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (identityMat (two * one)) (two * one) (two * one))
      (two * one) (two * one) :=
    ipra_chain matEq_trans [
      matKron_congr_matEq (matEq_refl _ _ _) (seed_regRep_eq_sg Y),
      matKron_scale_right (GaussianPolynomialDeterminantTerms.cell Y zero zero)
        (identityMat two) (identityMat one) two two one one,
      scaleMat_congr_matEq (rationalEq_refl _) (matKron_id two one)]
  have hr : Γ ⊢[PRAAx] matEq
      (matKron (identityMat two) (regRep TraceOrder.seed.E one Y) two two one one)
      (scaleMat (GaussianPolynomialDeterminantTerms.cell Y zero zero) (identityMat two) two two) two two := by
    have h := hr_raw; ipra_rw [hmul] at h using [subst_matEq, subst_scaleMat, subst_identityMat]; exact h
  exact matEq_trans hl (matEq_symm hr)

private theorem firstBlock_axis_of_second_zero_sg {X : PTm n}
    (hz : Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell X one zero) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two one) (matMul (projection two one) X one two one) two one one)
      X two one := by
  let s := GaussianPolynomialDeterminantTerms.cell X zero zero
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (one : PTm n) zero
  have hX : Γ ⊢[PRAAx] matEq X (scaleMat s e₀ two one) two one := RationalTwoByTwo.first_line hz
  have hunit := firstBlock_unit_two_sg (Γ := Γ)
  have hpi : Γ ⊢[PRAAx] matEq (matMul (projection two one) (inclusion two one) one two one)
      (identityMat one) one one :=
    projection_inclusion Common.one_le_two (Common.mul_one_right two).eqSymm
  have hPX : Γ ⊢[PRAAx] matEq (matMul (projection two one) X one two one)
      (scaleMat s e₁ one one) one one :=
    ipra_chain matEq_trans [
      matMul_congr_right (projection two one) one two one hX,
      scaleMat_mul_left s (projection two one) e₀ one two one,
      scaleMat_congr_matEq (rationalEq_refl s)
        (matMul_congr_right (projection two one) one two one (matEq_symm hunit)),
      scaleMat_congr_matEq (rationalEq_refl s)
        (matEq_symm (matMul_assoc (projection two one) (inclusion two one) e₁ one two one one)),
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_congr_left e₁ one one one hpi),
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left e₁ one one)]
  exact ipra_chain matEq_trans [
    matMul_congr_right (inclusion two one) two one one hPX,
    scaleMat_mul_left s (inclusion two one) e₁ two one one,
    scaleMat_congr_matEq (rationalEq_refl s) hunit,
    matEq_symm hX]

/-- `realQuadraticOrderProgram c d` (`prime d`, `d = 4c + 1`) is a degree-2 `CyclicFixedAxis`
Galois extension of `ℚ` (`seedOrderProgram`). -/
theorem realQuadratic_cyclicFixedAxis (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    CyclicFixedAxis M x p seedOrderProgram RationalQuadratic.conjugation two := by
  intro p
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hgen : UnitalTransport M x p p RationalQuadratic.conjugation :=
    ⟨hord, hord,
      of_derivation .nil RationalQuadratic.integer_conjugation,
      of_derivation .nil quadratic_conj_e0⟩
  refine ⟨hgen, of_derivation .nil seed_orderData, of_derivation .nil Common.one_le_two,
    of_derivation .nil (Common.mul_one_right two).eqSymm,
    of_derivation .nil (starAlg_respects (realQuadratic_conjugation_star c)),
    of_derivation .nil (starAlg_period_two (realQuadratic_conjugation_star c)),
    of_derivation .nil firstBlock_unit_two_sg,
    fun Y => of_derivation .nil (firstBlock_regular_two_sg (realQuadratic_conjugation_star c).andE₁.andE₁ Y),
    fun {X} _ fix => by
      ipra_derive [fix]
      have hz := fixed_second
        (at00 scalarOne scalarOne scalarZero (negative scalarOne))
        (at01 scalarOne scalarOne scalarZero (negative scalarOne)) fix
      exact firstBlock_axis_of_second_zero_sg hz⟩

theorem realQuadratic_cyclicInclusion (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    CyclicInclusion M x p seedOrderProgram RationalQuadratic.conjugation
      (projection two one) (inclusion two one) two :=
  (realQuadratic_cyclicFixedAxis M x hd disc).included

theorem realQuadratic_relativeNorm (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    RelativeNorm M x p.enlarged seedOrderProgram.enlarged
      (cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
        (projection two one) two) two :=
  (realQuadratic_cyclicFixedAxis M x hd disc).relativeNorm

end RealQuadraticOrderAndCyclic

-- ============================================================================
-- Section 2: Indefinite norm identity `4N = ||A|² - d|z₁|²|` & `NormTag`
-- ============================================================================

section RealQuadraticNormTag

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem algMul_scale_left_sg {F d s A B : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d (scaleMat s A d one) B)
      (scaleMat s (algMul F d A B) d one) d one :=
  matEq_trans (matMul_congr_left B d d one (regRep_scale s F d A))
    (scaleMat_mul_right s (regRep F d A) B d d one)

private theorem algMul_scale_right_sg {F d s A B : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d A (scaleMat s B d one))
      (scaleMat s (algMul F d A B) d one) d one :=
  scaleMat_mul_left s (regRep F d A) B d d one

private theorem algMul_add_left_sg {F d A B C : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d (matAdd A B d one) C)
      (matAdd (algMul F d A C) (algMul F d B C) d one) d one :=
  matEq_trans (matMul_congr_left C d d one (regRep_add F d A B))
    (matMul_add_left (regRep F d A) (regRep F d B) C d d one)

private theorem algMul_leftUnit_sg {F e d X : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg F e d) :
    Γ ⊢[PRAAx] matEq (algMul F d e X) X d one :=
  matEq_trans (matMul_congr_left X d d one (isRatAlg_leftUnit hAlg)) (matMul_id_left X d one)

private theorem norm_algStar_eq_sg {E e C d Y : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (iC : Γ ⊢[PRAAx] integerRect C d d)
    (iY : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] norm E d (algStar C d Y) ≐ norm E d Y := by
  have iYs := integer_mul iC iY
  exact natCode_inj (rationalEq_trans
    (rationalEq_symm (RationalDeterminantTransfer.absolute_weight (RationalIntegralBlocks.integer_regular base iYs)))
    (rationalEq_trans (RationalAbsoluteProduct.abs_congr (RationalStarAlgebraTraceForm.algNorm_star E e C d Y hS))
      (RationalDeterminantTransfer.absolute_weight (RationalIntegralBlocks.integer_regular base iY))))

private theorem norm_neg_eq_sg {E e C Y : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C two)
    (base : Γ ⊢[PRAAx] integerBasis E two)
    (ie : Γ ⊢[PRAAx] integerRect e two one)
    (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    Γ ⊢[PRAAx] norm E two (matNeg Y two one) ≐ norm E two Y := by
  have alg := hS.andE₁.andE₁
  have hsq : Γ ⊢[PRAAx] matEq (algMul E two (matNeg e two one) (matNeg e two one)) e two one :=
    ipra_chain matEq_trans [
      matMul_congr_left _ two two one (regRep_neg E two e),
      matMul_neg_left (regRep E two e) (matNeg e two one) two two one,
      matNeg_congr_matEq (matMul_neg_right (regRep E two e) e two two one),
      matNeg_neg (algMul E two e e) two one,
      algMul_leftUnit_sg alg]
  have hn1 : Γ ⊢[PRAAx] norm E two (matNeg e two one) ≐ one := by
    have hprod := (norm_product alg base (integer_neg ie) (integer_neg ie)).eqTrans
      ((norm_congr E hsq).eqTrans (norm_unit alg base ie))
    exact dvd_antisymm (dvd_of_multiple hprod.eqSymm) (dvd_of_multiple (one_mul _).eqSymm)
  have hmul : Γ ⊢[PRAAx] matEq (algMul E two (matNeg e two one) Y) (matNeg Y two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_left Y two two one (regRep_neg E two e),
      matMul_neg_left (regRep E two e) Y two two one,
      matNeg_congr_matEq (algMul_leftUnit_sg alg)]
  exact (norm_congr E (matEq_symm hmul)).eqTrans
    ((norm_product alg base (integer_neg ie) iY).eqSymm.eqTrans
      ((congrMul hn1 (.eqRefl _)).eqTrans (one_mul _)))

private theorem sq_lt_sq_sg {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (a * a) (b * b) := by
  have hb1 : Γ ⊢[PRAAx] le (succ zero) b := lt_of_le_of_lt (zero_le a) h
  have h1 : Γ ⊢[PRAAx] le (a * a) (a * b) := Common.mul_le_mul (le_refl a) (le_of_lt h)
  have h2 : Γ ⊢[PRAAx] lt (a * b) (b * b) := Order.mul_lt_mul_right hb1 h
  exact lt_of_le_of_lt h1 h2

private theorem sq_eq_cancel_sg {a b : PTm n} (h : Γ ⊢[PRAAx] a * a ≐ b * b) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (le_total a b) ?_ ?_
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ Prf.hyp0
    exact .botE _ (lt_irrefl _ _ (lt_congr (.eqRefl _) h.wk.wk.eqSymm (sq_lt_sq_sg Prf.hyp0)))
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ Prf.hyp0.eqSymm
    exact .botE _ (lt_irrefl _ _ (lt_congr (.eqRefl _) h.wk.wk (sq_lt_sq_sg Prf.hyp0)))

private theorem norm_eq_of_mul_star_pos_or_neg {E e C Y M : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C two)
    (base : Γ ⊢[PRAAx] integerBasis E two)
    (ie : Γ ⊢[PRAAx] integerRect e two one)
    (iC : Γ ⊢[PRAAx] integerRect C two two)
    (iY : Γ ⊢[PRAAx] integerRect Y two one)
    (hprod : Γ ⊢[PRAAx]
      matEq (algMul E two Y (algStar C two Y)) (scaleMat (natCode M) e two one) two one ⋎
      matEq (algMul E two Y (algStar C two Y)) (matNeg (scaleMat (natCode M) e two one) two one) two one) :
    Γ ⊢[PRAAx] norm E two Y ≐ M := by
  have alg := hS.andE₁.andE₁
  have iYs := integer_mul iC iY
  have h1 : Γ ⊢[PRAAx] norm E two Y * norm E two Y ≐ norm E two (algMul E two Y (algStar C two Y)) :=
    (congrMul (.eqRefl _) (norm_algStar_eq_sg hS base iC iY).eqSymm).eqTrans
      (norm_product alg base iY iYs)
  have hM : Γ ⊢[PRAAx] norm E two (scaleMat (natCode M) e two one) ≐ M * M :=
    (norm_dilation M base ie).eqTrans
      ((congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring :
          Γ ⊢[PRAAx] pw M two ≐ M * M) (norm_unit alg base ie)).eqTrans (Common.mul_one_right _))
  refine .orE hprod ?_ ?_
  · exact sq_eq_cancel_sg (h1.wk.eqTrans ((norm_congr E Prf.hyp0).eqTrans hM.wk))
  · exact sq_eq_cancel_sg (h1.wk.eqTrans ((norm_congr E Prf.hyp0).eqTrans
      ((norm_neg_eq_sg hS base ie (integer_scale M ie)).wk.eqTrans hM.wk)))

/-- Expand `(α e + β J)(α e - β J) = (|α|² - K |β|²) e` when `J² = +K e`. -/
private theorem algMul_conj_pair_pos {F e J K : PTm n} {α β : ZT n}
    (hC : Γ ⊢[PRAAx] isCommRatAlg F e two)
    (hJ2 : Γ ⊢[PRAAx] matEq (algMul F two J J) (scaleMat (natCode K) e two one) two one) :
    let a := normalize α one
    let b := normalize β one
    Γ ⊢[PRAAx] matEq
      (algMul F two
        (matAdd (scaleMat a e two one) (scaleMat b J two one) two one)
        (matSub (scaleMat a e two one) (scaleMat b J two one) two one))
      (matSub (scaleMat (natCode (zabs α * zabs α)) e two one)
        (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one := by
  intro a b
  have hAlg := hC.andE₁
  have hae : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat a e two one) (scaleMat a e two one))
      (scaleMat (natCode (zabs α * zabs α)) e two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_sg,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_sg,
      scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit_sg hAlg)),
      scaleMat_scaleMat a a e two one,
      scaleMat_congr_matEq (rationalEq_of_eq (signed_square α)) (matEq_refl _ _ _)]
  have hab : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat a e two one) (scaleMat b J two one))
      (scaleMat (multiply a b) J two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_sg,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_sg,
      scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit_sg hAlg)),
      scaleMat_scaleMat a b J two one]
  have hba : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat b J two one) (scaleMat a e two one))
      (scaleMat (multiply a b) J two one) two one :=
    matEq_trans (RationalCoupled.algMul_comm hC _ _) hab
  have hbb : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat b J two one) (scaleMat b J two one))
      (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_sg,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_sg,
      scaleMat_scaleMat b b (algMul F two J J) two one,
      scaleMat_congr_matEq (rationalEq_of_eq (signed_square β)) hJ2,
      scaleMat_scaleMat _ _ e two one,
      scaleMat_congr_matEq (rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr (mul_comm _ _))))
        (matEq_refl _ _ _)]
  exact ipra_chain matEq_trans [
    algMul_add_left_sg,
    matAdd_congr_matEq
      (matEq_trans (matMul_sub_right _ _ _ two two one) (matSub_congr_matEq hae hab))
      (matEq_trans (matMul_sub_right _ _ _ two two one) (matSub_congr_matEq hba hbb)),
    (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
      (matAdd
        (matSub (scaleMat (natCode (zabs α * zabs α)) e two one) (scaleMat (multiply a b) J two one) two one)
        (matSub (scaleMat (multiply a b) J two one)
          (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one)
      (matSub (scaleMat (natCode (zabs α * zabs α)) e two one)
        (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one)]

private theorem cell_scale_stdCol_diag_sg (s : PTm n) {k : PTm n} (hk : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell (scaleMat s (stdCol two k) two one) k zero) s :=
  rationalEq_trans (rationalEq_of_eq (scaleMat_at s (stdCol two k) two one k zero hk (le_refl one)))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl s)
      (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag two k k hk hk (.eqRefl k))))
      (rationalEq_multiply_one_right s))

private theorem cell_scale_stdCol_off_sg (s : PTm n) {i k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i two) (hk : Γ ⊢[PRAAx] lt k two) (hne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell (scaleMat s (stdCol two k) two one) i zero) scalarZero :=
  rationalEq_trans (rationalEq_of_eq (scaleMat_at s (stdCol two k) two one i zero hi (le_refl one)))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl s)
      (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_off two k i hi hk hne)))
      (rationalEq_multiply_zero_right (rationalEq_refl scalarZero)))

private theorem rationalEq_neg_scalarOne_sg :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (negative (scalarOne : PTm n))
      (normalize (ZT.ofNat zero - ZT.ofNat one) one) :=
  rationalEq_trans
    (rationalEq_of_eq (RationalAlgebra.negative_minus_multiply scalarOne))
    (rationalEq_trans
      (rationalEq_multiply_one_right RationalAlgebra.minusOne)
      (rationalEq_of_eq (normalize_one_congr (by ipra_lc))))

private theorem real_J_sq {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    let e₀ := stdCol (two : PTm n) zero
    let e₁ := stdCol (two : PTm n) one
    let J := matSub (scaleMat (natCode two) e₁ two one) e₀ two one
    Γ ⊢[PRAAx] matEq (algMul (realBasis c) two J J) (scaleMat (natCode d) e₀ two one) two one := by
  intro e₀ e₁ J
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have hne := h01
  have hreg1 : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two e₁) (realCompanion c) two two :=
    matEq_trans (regRep_stdCol (realBasis c) two one h1lt2) (matEq_of_eq (realBasis_one_sg c))
  have hcol : Γ ⊢[PRAAx] matEq (colOfMat (realCompanion c) one two)
      (matAdd e₁ (scaleMat (natCode c) e₀ two one) two one) two one := by
    refine column_eq ?_ ?_
    · exact rationalEq_trans
        (rationalEq_of_eq ((colOfMat_at _ _ _ _ h0lt2).eqTrans (at01 _ _ _ _)))
        (rationalEq_symm (rationalEq_trans
          (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr
            (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_off two one zero h0lt2 h1lt2 h01))
            (cell_scale_stdCol_diag_sg (natCode c) h0lt2))
            (rationalEq_add_zero_left _))))
    · exact rationalEq_trans
        (rationalEq_of_eq ((colOfMat_at _ _ _ _ h1lt2).eqTrans (at11 _ _ _ _)))
        (rationalEq_symm (rationalEq_trans
          (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr
            (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one)))
            (cell_scale_stdCol_off_sg (natCode c) h1lt2 h0lt2 h10))
            (rationalEq_trans (rationalEq_of_eq (RationalAlgebra.add_commutative _ _)) (rationalEq_add_zero_left _)))))
  have hw2 : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two e₁ e₁)
      (matAdd e₁ (scaleMat (natCode c) e₀ two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_left e₁ two two one hreg1,
      matMul_stdCol (realCompanion c) two two one h1lt2,
      hcol]
  have hS : Γ ⊢[PRAAx] isStarAlg (realBasis c) e₀ RationalQuadratic.conjugation two :=
    realQuadratic_conjugation_star c
  have hC := hS.andE₁
  have hAlg := hC.andE₁
  let S := scaleMat (natCode two) e₁ two one
  have h2w : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two e₁ e₀) e₁ two one :=
    matEq_trans (RationalCoupled.algMul_comm hC _ _) (algMul_leftUnit_sg hAlg)
  have h2w_add : Γ ⊢[PRAAx] matEq (matAdd S S two one)
      (scaleMat (natCode (two * two)) e₁ two one) two one :=
    matEq_trans (nat_scale_add two two e₁ two one)
      (nat_scale_congr e₁ two one (by ipra_ring : Γ ⊢[PRAAx] two + two ≐ two * two))
  have hSS : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two S S)
      (scaleMat (natCode (two * two)) (algMul (realBasis c) two e₁ e₁) two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_sg,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_sg,
      scaleMat_scaleMat _ _ _ two one,
      scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply two two)) (matEq_refl _ _ _)]
  have hJ_expand : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two J J)
      (matAdd (scaleMat (natCode (two * two)) (scaleMat (natCode c) e₀ two one) two one) e₀ two one)
      two one := by
    have hSe0 : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two S e₀) S two one :=
      matEq_trans algMul_scale_left_sg (scaleMat_congr_matEq (rationalEq_refl _) h2w)
    have he0S : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two e₀ S) S two one :=
      matEq_trans (RationalCoupled.algMul_comm hC _ _) hSe0
    have he0e0 : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two e₀ e₀) e₀ two one :=
      algMul_leftUnit_sg hAlg
    have hstep1 := ipra_chain matEq_trans [
      matMul_congr_left J two two one (RationalStarAlgebraTraceForm.regRep_sub (realBasis c) two S e₀),
      RationalMatrixTraceAndProjectors.matMul_sub_left _ _ J two two one,
      matSub_congr_matEq
        (matEq_trans (matMul_sub_right _ S e₀ two two one) (matSub_congr_matEq hSS hSe0))
        (matEq_trans (matMul_sub_right _ S e₀ two two one) (matSub_congr_matEq he0S he0e0)),
      matSub_congr_matEq
        (matSub_congr_matEq
          (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hw2)
            (RationalMatrixDistributivity.scaleMat_add _ _ _ _ _))
          (matEq_refl _ _ _))
        (matEq_refl _ _ _)]
    exact ipra_chain matEq_trans [
      hstep1,
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matSub
          (matSub
            (matAdd (scaleMat (natCode (two * two)) e₁ two one)
              (scaleMat (natCode (two * two)) (scaleMat (natCode c) e₀ two one) two one) two one)
            S two one)
          (matSub S e₀ two one) two one)
        (matAdd
          (matSub (scaleMat (natCode (two * two)) e₁ two one) (matAdd S S two one) two one)
          (matAdd (scaleMat (natCode (two * two)) (scaleMat (natCode c) e₀ two one) two one) e₀ two one)
          two one) two one),
      matAdd_congr_matEq
        (matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) h2w_add)
          (RationalMatrixTraceAndProjectors.matSub_self _ two one))
        (matEq_refl _ _ _),
      RationalBlockTriangular.matAdd_zero_left _ two one]
  exact ipra_chain matEq_trans [
    hJ_expand,
    matAdd_congr_matEq
      (matEq_trans (scaleMat_scaleMat _ _ e₀ two one)
        (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply (two * two) c)) (matEq_refl _ _ _)))
      (matEq_symm (scaleMat_one e₀ two one)),
    nat_scale_add (two * two * c) one e₀ two one,
    nat_scale_congr e₀ two one disc.eqSymm]

/-- **Indefinite norm identity for `𝒪_d = ℤ[(1 + √d)/2]` (`d = 4c + 1`)**:
for any integral `Y = (z₀, z₁)ᵀ`, letting `A = 2 z₀ + z₁` and `N = norm (realBasis c) two Y`,
either `|A|² = d |z₁|² + 4N` or `d |z₁|² = |A|² + 4N`. -/
theorem realQuadratic_four_mul_norm_cases {c d Y : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one)
    (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    let z₀ := numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero)
    let z₁ := numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)
    let A := ZT.ofNat two * z₀ + z₁
    Γ ⊢[PRAAx]
      (zabs A * zabs A ≐ d * (zabs z₁ * zabs z₁) + two * two * norm (realBasis c) two Y) ⋎
      (d * (zabs z₁ * zabs z₁) ≐ zabs A * zabs A + two * two * norm (realBasis c) two Y) := by
  intro z₀ z₁ A
  let E := realBasis c
  let C : PTm n := RationalQuadratic.conjugation
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (two : PTm n) one
  let J := matSub (scaleMat (natCode two) e₁ two one) e₀ two one
  have hS : Γ ⊢[PRAAx] isStarAlg E e₀ C two := realQuadratic_conjugation_star c
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have hbase : Γ ⊢[PRAAx] integerBasis E two :=
    RationalTwoByTwo.integer_generators (RationalTwoByTwo.integer_square
      (RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat zero))
      (RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat c))
      (RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat one))
      (RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat one)))
  have ie : Γ ⊢[PRAAx] integerRect e₀ two one := integer_standard low
  have iC : Γ ⊢[PRAAx] integerRect C two two := RationalQuadratic.integer_conjugation
  have hJ2 := real_J_sq disc
  have h2Y_decomp : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) Y two one)
      (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one := by
    have hy0 : Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell Y zero zero)
        (normalize z₀ one) :=
      rationalEq_trans (RationalRowPrefix.signed_value (RationalIntegralBlocks.integer_at iY h0lt2 (le_refl one)))
        (rationalEq_of_eq (RationalSignedInteger.normalize_one z₀).eqSymm)
    have hy1 : Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell Y one zero)
        (normalize z₁ one) :=
      rationalEq_trans (RationalRowPrefix.signed_value (RationalIntegralBlocks.integer_at iY h1lt2 (le_refl one)))
        (rationalEq_of_eq (RationalSignedInteger.normalize_one z₁).eqSymm)
    refine column_eq ?_ ?_
    · have hl : Γ ⊢[PRAAx] RationalArgmin.rationalEq
          (GaussianPolynomialDeterminantTerms.cell (scaleMat (natCode two) Y two one) zero zero)
          (normalize (ZT.ofNat two * z₀) one) :=
        rationalEq_trans (rationalEq_of_eq (scaleMat_at (natCode two) Y two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hy0)
            (rationalEq_of_eq (normalize_one_mul (ZT.ofNat two) z₀)))
      have hJ0 : Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell J zero zero)
          (normalize (ZT.ofNat zero - ZT.ofNat one) one) :=
        rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
            (cell_scale_stdCol_off_sg (natCode two) h0lt2 h1lt2 h01)
            (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero))))
            (rationalEq_trans (rationalEq_add_zero_left (negative scalarOne)) rationalEq_neg_scalarOne_sg))
      have hr : Γ ⊢[PRAAx] RationalArgmin.rationalEq
          (GaussianPolynomialDeterminantTerms.cell
            (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) zero zero)
          (normalize (ZT.ofNat two * z₀) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_diag_sg _ h0lt2)
            (rationalEq_trans (rationalEq_of_eq (scaleMat_at _ J two one zero zero h0lt2 (le_refl one)))
              (rationalEq_multiply_congr (rationalEq_refl _) hJ0)))
            (rationalEq_of_eq ((RationalAlgebra.add_congr (.eqRefl _) (normalize_one_mul _ _)).eqTrans
              ((normalize_one_add _ _).eqTrans (normalize_one_congr (by dsimp only [A]; ipra_lc))))))
      exact rationalEq_trans hl (rationalEq_symm hr)
    · have hl : Γ ⊢[PRAAx] RationalArgmin.rationalEq
          (GaussianPolynomialDeterminantTerms.cell (scaleMat (natCode two) Y two one) one zero)
          (normalize (ZT.ofNat two * z₁) one) :=
        rationalEq_trans (rationalEq_of_eq (scaleMat_at (natCode two) Y two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hy1)
            (rationalEq_of_eq (normalize_one_mul (ZT.ofNat two) z₁)))
      have hJ1 : Γ ⊢[PRAAx] RationalArgmin.rationalEq (GaussianPolynomialDeterminantTerms.cell J one zero)
          (natCode two) :=
        rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
            (cell_scale_stdCol_diag_sg (natCode two) h1lt2)
            (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_off two zero one h1lt2 h0lt2 h10)))
            (rationalEq_trans (rationalEq_of_eq (RationalDivision.subtract_zero_right _)) (rationalEq_recode _)))
      have hr : Γ ⊢[PRAAx] RationalArgmin.rationalEq
          (GaussianPolynomialDeterminantTerms.cell
            (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) one zero)
          (normalize (ZT.ofNat two * z₁) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_off_sg _ h1lt2 h0lt2 h10)
            (rationalEq_trans (rationalEq_of_eq (scaleMat_at _ J two one one zero h1lt2 (le_refl one)))
              (rationalEq_multiply_congr (rationalEq_refl _) hJ1)))
            (rationalEq_trans (rationalEq_add_zero_left _)
              (rationalEq_of_eq ((normalize_one_mul z₁ (ZT.ofNat two)).eqTrans
                (normalize_one_congr (by ipra_lc))))))
      exact rationalEq_trans hl (rationalEq_symm hr)
  have hCe0 : Γ ⊢[PRAAx] matEq (algStar C two e₀) e₀ two one := quadratic_conj_e0
  have hCJ : Γ ⊢[PRAAx] matEq (algStar C two J) (matNeg J two one) two one := by
    have hCe1 : Γ ⊢[PRAAx] matEq (algStar C two e₁) (matSub e₀ e₁ two one) two one := by
      refine matEq_trans (matMul_stdCol C two two one h1lt2) (column_eq ?_ ?_)
      · exact rationalEq_trans
          (rationalEq_of_eq ((colOfMat_at _ _ _ _ h0lt2).eqTrans (at01 scalarOne scalarOne scalarZero (negative scalarOne))))
          (rationalEq_symm (rationalEq_trans
            (rationalEq_of_eq (matSub_at _ _ two one zero zero h0lt2 (le_refl one)))
            (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
              (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)))
              (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_off two one zero h0lt2 h1lt2 h01)))
              (rationalEq_trans (rationalEq_of_eq (RationalDivision.subtract_zero_right _)) (rationalEq_recode _)))))
      · exact rationalEq_trans
          (rationalEq_of_eq ((colOfMat_at _ _ _ _ h1lt2).eqTrans (at11 scalarOne scalarOne scalarZero (negative scalarOne))))
          (rationalEq_symm (rationalEq_trans
            (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
            (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
              (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_off two zero one h1lt2 h0lt2 h10))
              (rationalEq_of_eq (RationalStarAlgebraTraceForm.stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one))))
              (rationalEq_add_zero_left (negative scalarOne)))))
    have h2e : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) e₀ two one) (matAdd e₀ e₀ two one) two one :=
      ipra_chain matEq_trans [
        nat_scale_congr e₀ two one (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one),
        matEq_symm (nat_scale_add one one e₀ two one),
        matAdd_congr_matEq (scaleMat_one e₀ two one) (scaleMat_one e₀ two one)]
    exact ipra_chain matEq_trans [
      matMul_sub_right C (scaleMat (natCode two) e₁ two one) e₀ two two one,
      matSub_congr_matEq
        (matEq_trans (scaleMat_mul_left _ C e₁ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe1))
        hCe0,
      matSub_congr_matEq (RationalMatrixTraceAndProjectors.scaleMat_sub (natCode two) e₀ e₁ two one) (matEq_refl _ _ _),
      matSub_congr_matEq (matSub_congr_matEq h2e (matEq_refl _ _ _)) (matEq_refl _ _ _),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matSub (matSub (matAdd e₀ e₀ two one) (scaleMat (natCode two) e₁ two one) two one) e₀ two one)
        (matNeg (matSub (scaleMat (natCode two) e₁ two one) e₀ two one) two one) two one)]
  have h2Ys : Γ ⊢[PRAAx] matEq (algStar C two (scaleMat (natCode two) Y two one))
      (matSub (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_right C two two one h2Y_decomp,
      matMul_add_right C _ _ two two one,
      matAdd_congr_matEq
        (matEq_trans (scaleMat_mul_left _ C e₀ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe0))
        (matEq_trans (scaleMat_mul_left _ C J two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCJ)),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) (matNeg J two one) two one) two one)
        (matSub (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one)]
  have hprod := matEq_trans
    (matMul_congr_left _ two two one (regRep_congr_matEq h2Y_decomp))
    (matEq_trans (matMul_congr_right _ two two one h2Ys)
      (algMul_conj_pair_pos (K := d) hS.andE₁ hJ2))
  have i2Y : Γ ⊢[PRAAx] integerRect (scaleMat (natCode two) Y two one) two one :=
    integer_scale two iY
  have hdil : Γ ⊢[PRAAx] norm E two (scaleMat (natCode two) Y two one) ≐ two * two * norm E two Y :=
    (norm_dilation two hbase iY).eqTrans
      (congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring :
        Γ ⊢[PRAAx] pw two two ≐ two * two) (.eqRefl _))
  let A₀ := zabs A * zabs A
  let B₀ := d * (zabs z₁ * zabs z₁)
  refine .orE (le_total B₀ A₀) ?_ ?_
  · let Δ := (le B₀ A₀) :: Γ
    have hsplit : Δ ⊢[PRAAx] A₀ ≐ B₀ + monus A₀ B₀ := eq_add_of_le Prf.hyp0
    have hsub : Δ ⊢[PRAAx] matEq
        (matSub (scaleMat (natCode A₀) e₀ two one) (scaleMat (natCode B₀) e₀ two one) two one)
        (scaleMat (natCode (monus A₀ B₀)) e₀ two one) two one :=
      ipra_chain matEq_trans [
        matSub_congr_matEq
          (matEq_trans (nat_scale_congr e₀ two one hsplit) (matEq_symm (nat_scale_add B₀ (monus A₀ B₀) e₀ two one)))
          (matEq_refl _ _ _),
        (by ipra_mat_expr : Δ ⊢[PRAAx] matEq
          (matSub (matAdd (scaleMat (natCode B₀) e₀ two one) (scaleMat (natCode (monus A₀ B₀)) e₀ two one) two one)
            (scaleMat (natCode B₀) e₀ two one) two one)
          (scaleMat (natCode (monus A₀ B₀)) e₀ two one) two one)]
    have hn := norm_eq_of_mul_star_pos_or_neg hS.wk hbase.wk ie.wk iC.wk i2Y.wk
      (.orI₁ (matEq_trans hprod.wk hsub))
    exact .orI₁ (hsplit.eqTrans (congrAdd (.eqRefl B₀) (hn.eqSymm.eqTrans hdil.wk)))
  · let Δ := (le A₀ B₀) :: Γ
    have hsplit : Δ ⊢[PRAAx] B₀ ≐ A₀ + monus B₀ A₀ := eq_add_of_le Prf.hyp0
    have hsub : Δ ⊢[PRAAx] matEq
        (matSub (scaleMat (natCode A₀) e₀ two one) (scaleMat (natCode B₀) e₀ two one) two one)
        (matNeg (scaleMat (natCode (monus B₀ A₀)) e₀ two one) two one) two one :=
      ipra_chain matEq_trans [
        matSub_congr_matEq (matEq_refl _ _ _)
          (matEq_trans (nat_scale_congr e₀ two one hsplit) (matEq_symm (nat_scale_add A₀ (monus B₀ A₀) e₀ two one))),
        (by ipra_mat_expr : Δ ⊢[PRAAx] matEq
          (matSub (scaleMat (natCode A₀) e₀ two one)
            (matAdd (scaleMat (natCode A₀) e₀ two one) (scaleMat (natCode (monus B₀ A₀)) e₀ two one) two one) two one)
          (matNeg (scaleMat (natCode (monus B₀ A₀)) e₀ two one) two one) two one)]
    have hn := norm_eq_of_mul_star_pos_or_neg hS.wk hbase.wk ie.wk iC.wk i2Y.wk
      (.orI₂ (matEq_trans hprod.wk hsub))
    exact .orI₂ (hsplit.eqTrans (congrAdd (.eqRefl A₀) (hn.eqSymm.eqTrans hdil.wk)))

private theorem rb_one_of_prime_sg {d : PTm n} (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] rb d one ≐ one := by
  have h1lt : Γ ⊢[PRAAx] lt one d := hd.andE₁
  have hbit : Γ ⊢[PRAAx] inst2 sqB one (pairT d one) ≐ one :=
    (sq_at one d one).eqTrans (eqb_of_eq (congrAp2 remF (one_mul one) (.eqRefl d)))
  have hne : Γ ⊢[PRAAx] neg (inst2 sqB one (pairT d one) ≐ zero) :=
    .impI (one_ne_zero _ (hbit.wk.eqSymm.eqTrans Prf.hyp0))
  have hex := ex_intro (f := sqB) hne h1lt
  exact .orE (ex_cases sqB d (pairT d one))
    (.botE _ (one_ne_zero _ (hex.wk.eqSymm.eqTrans Prf.hyp0))) Prf.hyp0

private theorem rb_eq_one_of_sq_mod_sg {d r u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hmod : Γ ⊢[PRAAx] rem (r * r) d ≐ rem u d) :
    Γ ⊢[PRAAx] rb d u ≐ one := by
  have hd_pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_trans Common.one_le_two hd.andE₁)
  let r₀ := rem r d
  have hlt : Γ ⊢[PRAAx] lt r₀ d := (div_mod_at (x := r) hd_pos).andE₂
  have hsq : Γ ⊢[PRAAx] rem (r₀ * r₀) d ≐ rem u d :=
    (Division.rem_mul_congr_all (Division.rem_idempotent hd_pos (x := r))
      (Division.rem_idempotent hd_pos (x := r))).eqTrans hmod
  have hbit : Γ ⊢[PRAAx] inst2 sqB r₀ (pairT d u) ≐ one :=
    (sq_at r₀ d u).eqTrans (eqb_of_eq hsq)
  have hne : Γ ⊢[PRAAx] neg (inst2 sqB r₀ (pairT d u) ≐ zero) :=
    .impI (one_ne_zero _ (hbit.wk.eqSymm.eqTrans Prf.hyp0))
  have hex := ex_intro (f := sqB) hne hlt
  exact .orE (ex_cases sqB d (pairT d u))
    (.botE _ (one_ne_zero _ (hex.wk.eqSymm.eqTrans Prf.hyp0))) Prf.hyp0

private theorem pos_of_gcd_prime_one_sg {d u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hu : Γ ⊢[PRAAx] gcd d u ≐ one) :
    Γ ⊢[PRAAx] u ≐ succ (pred u) := by
  refine .orE (zero_or_succ u) ?_ Prf.hyp0
  let Δ := (u ≐ zero) :: Γ
  have hgd : Δ ⊢[PRAAx] gcd d u ≐ d :=
    (Gcd.congrGcd (.eqRefl d) Prf.hyp0).eqTrans (Gcd.gcd_zero_right d)
  exact .botE _ (lt_irrefl one _ (lt_congr (.eqRefl one) (hgd.eqSymm.eqTrans hu.wk) hd.wk.andE₁))

private theorem coprime_prime_of_not_dvd_sg {d K : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hnd : Γ ⊢[PRAAx] neg (dvd d K)) :
    Γ ⊢[PRAAx] gcd d K ≐ one := by
  let g := gcd d K
  have hg1 : Γ ⊢[PRAAx] dvd g d := (Gcd.gcd_dvd_all d K).andE₁
  have hg2 : Γ ⊢[PRAAx] dvd g K := (Gcd.gcd_dvd_all d K).andE₂
  refine .orE (zero_or_succ g) ?_ ?_
  · have hd0 : ((g ≐ zero) :: Γ) ⊢[PRAAx] d ≐ zero :=
      (Division.rem_by_zero d).eqSymm.eqTrans ((congrAp2 remF (.eqRefl d) Prf.hyp0.eqSymm).eqTrans hg1.wk)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hd0 hd.wk.andE₁) (zero_le _)))
  · refine .orE (zero_or_succ (pred g)) ?_ ?_
    · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
    · let Δ := (pred g ≐ succ (pred (pred g))) :: (g ≐ succ (pred g)) :: Γ
      have h2g : Δ ⊢[PRAAx] le two g :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hgd : Δ ⊢[PRAAx] g ≐ d := prime_eq_of_dvd hd.wk.wk h2g hg1.wk.wk
      exact .botE _ (hnd.wk.wk.impE ((congrAp2 remF (.eqRefl K) hgd.eqSymm).eqTrans hg2.wk.wk))

private theorem pw_split_of_le_sg (p : PTm n) {i e : PTm n} (h : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] pw p e ≐ pw p i * pw p (monus e i) :=
  (Combinatorics.BinomialTheorem.congrPw (.eqRefl p) (eq_add_of_le h)).eqTrans (pw_add p i (monus e i))

private theorem rem_one_sg (z : PTm n) : Γ ⊢[PRAAx] rem z one ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt (rem z one) one := (div_mod_at (x := z) (.eqRefl one)).andE₂
  exact le_antisymm ((succ_monus_succ _ zero).eqSymm.eqTrans hlt) (zero_le _)

private theorem strip_prime_pow_indef (e : PTm n) {d K₀ a b u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (heq : Γ ⊢[PRAAx]
      (a * a ≐ d * (b * b) + (pw d e * K₀) * (pw d e * K₀) * u) ⋎
      (d * (b * b) ≐ a * a + (pw d e * K₀) * (pw d e * K₀) * u)) :
    Γ ⊢[PRAAx] dvd (pw d e) a ⋏ dvd (pw d e) b := by
  ipra_qfind_upto e with (dvd (pw (Syn.shift d) (var 0)) (Syn.shift a) ⋏ dvd (pw (Syn.shift d) (var 0)) (Syn.shift b))
  · exact .andI
      ((congrAp2 remF (.eqRefl a) (pw_zero d)).eqTrans (rem_one_sg a))
      ((congrAp2 remF (.eqRefl b) (pw_zero d)).eqTrans (rem_one_sg b))
  · let Δ := (lt (var 0) (Syn.shift e)) ::
      (dvd (pw (Syn.shift d) (var 0)) (Syn.shift a) ⋏ dvd (pw (Syn.shift d) (var 0)) (Syn.shift b)) ::
      Γ.map Fm.shift
    let i : PTm (n + 1) := var 0
    let d' := Syn.shift d; let a' := Syn.shift a; let b' := Syn.shift b
    let e' := Syn.shift e; let K' := Syn.shift K₀; let u' := Syn.shift u
    have hdp : Δ ⊢[PRAAx] prime d' := by
      have hs : Δ ⊢[PRAAx] (prime d).shift := hd.shift.wk.wk
      simpa only [Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, d', Syn.shift] using hs
    have hd_pos : Δ ⊢[PRAAx] d' ≐ succ (pred d') := Common.pos_of_one_le (le_trans Common.one_le_two hdp.andE₁)
    have hih : Δ ⊢[PRAAx] dvd (pw d' i) a' ⋏ dvd (pw d' i) b' := Prf.hyp1
    have hlt : Δ ⊢[PRAAx] lt i e' := Prf.hyp0
    have ha_fac : Δ ⊢[PRAAx] a' ≐ pw d' i * quo a' (pw d' i) := factor_of_dvd hih.andE₁
    have hb_fac : Δ ⊢[PRAAx] b' ≐ pw d' i * quo b' (pw d' i) := factor_of_dvd hih.andE₂
    have hpe_split : Δ ⊢[PRAAx] pw d' e' ≐ pw d' i * (d' * pw d' (monus e' (succ i))) :=
      (pw_split_of_le_sg d' hlt).eqTrans ((congrMul (pw_succ d' i) (.eqRefl _)).eqTrans (by ipra_ring))
    have hpos_pi : Δ ⊢[PRAAx] pw d' i * pw d' i ≐ succ (pred (pw d' i * pw d' i)) :=
      Common.pos_of_one_le (Common.one_le_mul _ _
        (pw_one_le (le_trans Common.one_le_two hdp.andE₁) i)
        (pw_one_le (le_trans Common.one_le_two hdp.andE₁) i))
    let ai := quo a' (pw d' i); let bi := quo b' (pw d' i)
    let R := d' * ((pw d' (monus e' (succ i)) * K') * (pw d' (monus e' (succ i)) * K') * u')
    have heq' : Δ ⊢[PRAAx] (a' * a' ≐ d' * (b' * b') + (pw d' e' * K') * (pw d' e' * K') * u') ⋎
        (d' * (b' * b') ≐ a' * a' + (pw d' e' * K') * (pw d' e' * K') * u') := by
      have hs : Δ ⊢[PRAAx] ((a * a ≐ d * (b * b) + (pw d e * K₀) * (pw d e * K₀) * u) ⋎
          (d * (b * b) ≐ a * a + (pw d e * K₀) * (pw d e * K₀) * u)).shift := heq.shift.wk.wk
      simpa [Fm.shift, Syn.shift, d', a', b', e', K', u', subst_ap2, PTm.subst_add, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
    have lift (t : PTm (n + 1)) (ht : Δ ⊢[PRAAx] t ≐ pw d' i * quo t (pw d' i))
        (hdt : Δ ⊢[PRAAx] dvd d' (quo t (pw d' i))) :
        Δ ⊢[PRAAx] dvd (pw d' (succ i)) t :=
      dvd_of_multiple (ht.eqTrans ((congrMul (.eqRefl (pw d' i)) (factor_of_dvd hdt)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] pw d' i * (d' * quo (quo t (pw d' i)) d') ≐
          (pw d' i * d') * quo (quo t (pw d' i)) d').eqTrans
          (congrMul (pw_succ d' i).eqSymm (.eqRefl _)))))
    refine .orE heq' ?_ ?_
    · let Δ₁ := (a' * a' ≐ d' * (b' * b') + (pw d' e' * K') * (pw d' e' * K') * u') :: Δ
      have hcur : Δ₁ ⊢[PRAAx] ai * ai ≐ d' * (bi * bi + R) := by
        apply Common.mul_cancel_eq hpos_pi.wk
        have hstep : Δ₁ ⊢[PRAAx] (pw d' i * pw d' i) * (ai * ai) ≐ (pw d' i * ai) * (pw d' i * ai) := by ipra_ring
        have hR : Δ₁ ⊢[PRAAx] d' * ((pw d' i * bi) * (pw d' i * bi)) +
            ((pw d' i * (d' * pw d' (monus e' (succ i)))) * K') *
            ((pw d' i * (d' * pw d' (monus e' (succ i)))) * K') * u' ≐
            (pw d' i * pw d' i) * (d' * (bi * bi + R)) := by dsimp only [R]; ipra_ring
        exact hstep.eqTrans ((congrMul ha_fac.wk.eqSymm ha_fac.wk.eqSymm).eqTrans
          (Prf.hyp0.eqTrans ((congrAdd
            (congrMul (.eqRefl d') (congrMul hb_fac.wk hb_fac.wk))
            (congrMul (congrMul (congrMul hpe_split.wk (.eqRefl K'))
              (congrMul hpe_split.wk (.eqRefl K'))) (.eqRefl u'))).eqTrans hR)))
      have hd_a2 : _ ⊢[PRAAx] dvd d' (ai * ai) := dvd_of_multiple hcur
      have hd_a : _ ⊢[PRAAx] dvd d' ai :=
        .orE (euclid_lemma_at hdp.wk hd_a2) Prf.hyp0 Prf.hyp0
      have hai_fac := factor_of_dvd hd_a
      have hmid : Δ₁ ⊢[PRAAx] d' * (quo ai d' * quo ai d') ≐ bi * bi + R := by
        apply Common.mul_cancel_eq hd_pos.wk
        have hstep : Δ₁ ⊢[PRAAx] d' * (d' * (quo ai d' * quo ai d')) ≐ (d' * quo ai d') * (d' * quo ai d') := by ipra_ring
        exact hstep.eqTrans ((congrMul hai_fac.eqSymm hai_fac.eqSymm).eqTrans hcur)
      have hd_b2 : Δ₁ ⊢[PRAAx] dvd d' (bi * bi) := by
        have hsum : Δ₁ ⊢[PRAAx] rem (bi * bi + R) d' ≐ zero :=
          (congrAp2 remF hmid.eqSymm (.eqRefl d')).eqTrans (dvd_of_multiple (.eqRefl _))
        exact (Division.rem_add_mul (bi * bi) d' ((pw d' (monus e' (succ i)) * K') *
          (pw d' (monus e' (succ i)) * K') * u')).eqSymm.eqTrans hsum
      have hd_b : Δ₁ ⊢[PRAAx] dvd d' bi :=
        .orE (euclid_lemma_at hdp.wk hd_b2) Prf.hyp0 Prf.hyp0
      have lift_case (t : PTm (n + 1)) (ht : Δ₁ ⊢[PRAAx] t ≐ pw d' i * quo t (pw d' i))
          (hdt : Δ₁ ⊢[PRAAx] dvd d' (quo t (pw d' i))) : Δ₁ ⊢[PRAAx] dvd (pw d' (succ i)) t :=
        dvd_of_multiple (ht.eqTrans ((congrMul (.eqRefl (pw d' i)) (factor_of_dvd hdt)).eqTrans
          ((by ipra_ring : Δ₁ ⊢[PRAAx] pw d' i * (d' * quo (quo t (pw d' i)) d') ≐
            (pw d' i * d') * quo (quo t (pw d' i)) d').eqTrans
            (congrMul (pw_succ d' i).eqSymm (.eqRefl _)))))
      exact .andI (lift_case a' ha_fac.wk hd_a) (lift_case b' hb_fac.wk hd_b)
    · let Δ₂ := (d' * (b' * b') ≐ a' * a' + (pw d' e' * K') * (pw d' e' * K') * u') :: Δ
      have hcur : Δ₂ ⊢[PRAAx] d' * (bi * bi) ≐ ai * ai + d' * R := by
        apply Common.mul_cancel_eq hpos_pi.wk
        have hstep : Δ₂ ⊢[PRAAx] (pw d' i * pw d' i) * (d' * (bi * bi)) ≐
            d' * ((pw d' i * bi) * (pw d' i * bi)) := by ipra_ring
        have hR : Δ₂ ⊢[PRAAx] (pw d' i * ai) * (pw d' i * ai) +
            ((pw d' i * (d' * pw d' (monus e' (succ i)))) * K') *
            ((pw d' i * (d' * pw d' (monus e' (succ i)))) * K') * u' ≐
            (pw d' i * pw d' i) * (ai * ai + d' * R) := by dsimp only [R]; ipra_ring
        exact hstep.eqTrans ((congrMul (.eqRefl d') (congrMul hb_fac.wk.eqSymm hb_fac.wk.eqSymm)).eqTrans
          (Prf.hyp0.eqTrans ((congrAdd (congrMul ha_fac.wk ha_fac.wk)
            (congrMul (congrMul (congrMul hpe_split.wk (.eqRefl K'))
              (congrMul hpe_split.wk (.eqRefl K'))) (.eqRefl u'))).eqTrans hR)))
      have hd_a2 : Δ₂ ⊢[PRAAx] dvd d' (ai * ai) := by
        have hsum : Δ₂ ⊢[PRAAx] rem (ai * ai + d' * R) d' ≐ zero :=
          (congrAp2 remF hcur.eqSymm (.eqRefl d')).eqTrans (dvd_of_multiple (.eqRefl _))
        exact (Division.rem_add_mul (ai * ai) d' R).eqSymm.eqTrans hsum
      have hd_a : Δ₂ ⊢[PRAAx] dvd d' ai :=
        .orE (euclid_lemma_at hdp.wk hd_a2) Prf.hyp0 Prf.hyp0
      have hai_fac := factor_of_dvd hd_a
      have hmid : Δ₂ ⊢[PRAAx] bi * bi ≐ d' * (quo ai d' * quo ai d') + R := by
        apply Common.mul_cancel_eq hd_pos.wk
        have hR : Δ₂ ⊢[PRAAx] (d' * quo ai d') * (d' * quo ai d') + d' * R ≐
            d' * (d' * (quo ai d' * quo ai d') + R) := by ipra_ring
        exact hcur.eqTrans ((congrAdd (congrMul hai_fac hai_fac) (.eqRefl _)).eqTrans hR)
      have hd_b2 : Δ₂ ⊢[PRAAx] dvd d' (bi * bi) := by
        have hsum : Δ₂ ⊢[PRAAx] rem (d' * (quo ai d' * quo ai d') + R) d' ≐ zero :=
          (congrAp2 remF (by dsimp only [R]; ipra_ring : Δ₂ ⊢[PRAAx] d' * (quo ai d' * quo ai d') + R ≐
            d' * (quo ai d' * quo ai d' + (pw d' (monus e' (succ i)) * K') *
              (pw d' (monus e' (succ i)) * K') * u')) (.eqRefl d')).eqTrans (dvd_of_multiple (.eqRefl _))
        exact (congrAp2 remF hmid (.eqRefl d')).eqTrans hsum
      have hd_b : Δ₂ ⊢[PRAAx] dvd d' bi :=
        .orE (euclid_lemma_at hdp.wk hd_b2) Prf.hyp0 Prf.hyp0
      have lift_case (t : PTm (n + 1)) (ht : Δ₂ ⊢[PRAAx] t ≐ pw d' i * quo t (pw d' i))
          (hdt : Δ₂ ⊢[PRAAx] dvd d' (quo t (pw d' i))) : Δ₂ ⊢[PRAAx] dvd (pw d' (succ i)) t :=
        dvd_of_multiple (ht.eqTrans ((congrMul (.eqRefl (pw d' i)) (factor_of_dvd hdt)).eqTrans
          ((by ipra_ring : Δ₂ ⊢[PRAAx] pw d' i * (d' * quo (quo t (pw d' i)) d') ≐
            (pw d' i * d') * quo (quo t (pw d' i)) d').eqTrans
            (congrMul (pw_succ d' i).eqSymm (.eqRefl _)))))
      exact .andI (lift_case a' ha_fac.wk hd_a) (lift_case b' hb_fac.wk hd_b)

/-- For `prime d` with `par d = 1` and `par (half d) = 0` (`d ≡ 1 (mod 4)`), `K ≥ 1`, and
`gcd d u = 1`, either `a² = d b² + K² u` or `d b² = a² + K² u` implies `rb d u = 1`. -/
private theorem indef_quad_form_rb_one_of_scaled {d K a b u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hhalf : Γ ⊢[PRAAx] par (half d) ≐ zero)
    (hK_pos : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd d u ≐ one)
    (heq : Γ ⊢[PRAAx] (a * a ≐ d * (b * b) + K * K * u) ⋎ (d * (b * b) ≐ a * a + K * K * u)) :
    Γ ⊢[PRAAx] rb d u ≐ one := by
  let e := val d K
  let K₀ := quo K (pw d e)
  have hK_fac : Γ ⊢[PRAAx] K ≐ pw d e * K₀ := factor_of_dvd (val_dvd (p := d) (m := K))
  have hK_succ : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK_pos
  have hnd : Γ ⊢[PRAAx] neg (dvd d K₀) := by
    refine .impI ((val_not_dvd (p := d) (m := K) hd.andE₁ hK_succ).wk.impE ?_)
    exact dvd_of_multiple (hK_fac.wk.eqTrans ((congrMul (.eqRefl (pw d e)) (factor_of_dvd Prf.hyp0)).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx] pw d e * (d * quo K₀ d) ≐ (pw d e * d) * quo K₀ d).eqTrans
        (congrMul (pw_succ d e).eqSymm (.eqRefl _)))))
  have hcopK : Γ ⊢[PRAAx] gcd d K₀ ≐ one := coprime_prime_of_not_dvd_sg hd hnd
  have hd_pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_trans Common.one_le_two hd.andE₁)
  have hcopK2 : Γ ⊢[PRAAx] gcd d (K₀ * K₀) ≐ one := coprime_mul hd_pos hcopK hcopK
  have hcopK2u : Γ ⊢[PRAAx] gcd d (K₀ * K₀ * u) ≐ one := coprime_mul hd_pos hcopK2 hu
  have heq' : Γ ⊢[PRAAx]
      (a * a ≐ d * (b * b) + (pw d e * K₀) * (pw d e * K₀) * u) ⋎
      (d * (b * b) ≐ a * a + (pw d e * K₀) * (pw d e * K₀) * u) :=
    .orE heq
      (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) (congrMul (congrMul hK_fac.wk hK_fac.wk) (.eqRefl u)))))
      (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) (congrMul (congrMul hK_fac.wk hK_fac.wk) (.eqRefl u)))))
  have hdv := strip_prime_pow_indef e hd heq'
  let a₀ := quo a (pw d e); let b₀ := quo b (pw d e)
  have ha_fac : Γ ⊢[PRAAx] a ≐ pw d e * a₀ := factor_of_dvd hdv.andE₁
  have hb_fac : Γ ⊢[PRAAx] b ≐ pw d e * b₀ := factor_of_dvd hdv.andE₂
  have hpos_pe : Γ ⊢[PRAAx] pw d e * pw d e ≐ succ (pred (pw d e * pw d e)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _
      (pw_one_le (le_trans Common.one_le_two hd.andE₁) e)
      (pw_one_le (le_trans Common.one_le_two hd.andE₁) e))
  have hrb_sq : Γ ⊢[PRAAx] rb d (K₀ * K₀) ≐ one := rb_eq_one_of_sq_mod_sg hd (.eqRefl _)
  have hrb_prod : Γ ⊢[PRAAx] rb d (K₀ * K₀ * u) ≐ one := by
    refine .orE heq' ?_ ?_
    · let Γ₁ := (a * a ≐ d * (b * b) + (pw d e * K₀) * (pw d e * K₀) * u) :: Γ
      have hred : Γ₁ ⊢[PRAAx] a₀ * a₀ ≐ d * (b₀ * b₀) + K₀ * K₀ * u := by
        apply Common.mul_cancel_eq hpos_pe.wk
        have hstep : Γ₁ ⊢[PRAAx] (pw d e * pw d e) * (a₀ * a₀) ≐ (pw d e * a₀) * (pw d e * a₀) := by ipra_ring
        have hR : Γ₁ ⊢[PRAAx] d * ((pw d e * b₀) * (pw d e * b₀)) + (pw d e * K₀) * (pw d e * K₀) * u ≐
            (pw d e * pw d e) * (d * (b₀ * b₀) + K₀ * K₀ * u) := by ipra_ring
        exact hstep.eqTrans ((congrMul ha_fac.wk.eqSymm ha_fac.wk.eqSymm).eqTrans
          (Prf.hyp0.eqTrans ((congrAdd (congrMul (.eqRefl d) (congrMul hb_fac.wk hb_fac.wk)) (.eqRefl _)).eqTrans hR)))
      have hmod : _ ⊢[PRAAx] rem (a₀ * a₀) d ≐ rem (K₀ * K₀ * u) d :=
        (congrAp2 remF hred (.eqRefl d)).eqTrans
          ((congrAp2 remF (add_comm _ _) (.eqRefl d)).eqTrans (Division.rem_add_mul (K₀ * K₀ * u) d (b₀ * b₀)))
      exact rb_eq_one_of_sq_mod_sg hd.wk hmod
    · let Γ₂ := (d * (b * b) ≐ a * a + (pw d e * K₀) * (pw d e * K₀) * u) :: Γ
      have hred : Γ₂ ⊢[PRAAx] d * (b₀ * b₀) ≐ a₀ * a₀ + K₀ * K₀ * u := by
        apply Common.mul_cancel_eq hpos_pe.wk
        have hstep : Γ₂ ⊢[PRAAx] (pw d e * pw d e) * (d * (b₀ * b₀)) ≐
            d * ((pw d e * b₀) * (pw d e * b₀)) := by ipra_ring
        have hR : Γ₂ ⊢[PRAAx] (pw d e * a₀) * (pw d e * a₀) + (pw d e * K₀) * (pw d e * K₀) * u ≐
            (pw d e * pw d e) * (a₀ * a₀ + K₀ * K₀ * u) := by ipra_ring
        exact hstep.eqTrans ((congrMul (.eqRefl d) (congrMul hb_fac.wk.eqSymm hb_fac.wk.eqSymm)).eqTrans
          (Prf.hyp0.eqTrans ((congrAdd (congrMul ha_fac.wk ha_fac.wk) (.eqRefl _)).eqTrans hR)))
      have hsum0 : _ ⊢[PRAAx] rem (a₀ * a₀ + K₀ * K₀ * u) d ≐ zero :=
        (congrAp2 remF hred.eqSymm (.eqRefl d)).eqTrans (dvd_of_multiple (.eqRefl _))
      have hmod : Γ₂ ⊢[PRAAx] rem (a₀ * a₀) d ≐ rem (pred d * (K₀ * K₀ * u)) d := by
        have hsum_neg : Γ₂ ⊢[PRAAx] rem ((a₀ * a₀ + K₀ * K₀ * u) + pred d * (K₀ * K₀ * u)) d ≐
            rem (pred d * (K₀ * K₀ * u)) d :=
          (Division.rem_add_congr_all (hsum0.eqTrans (rem_zero d).eqSymm) (.eqRefl _)).eqTrans
            (congrAp2 remF (zero_add _) (.eqRefl _))
        have halg : Γ₂ ⊢[PRAAx] (a₀ * a₀ + K₀ * K₀ * u) + pred d * (K₀ * K₀ * u) ≐
            a₀ * a₀ + d * (K₀ * K₀ * u) := by ipra_lc -𝔞 (K₀ * K₀ * u) * natEq hd_pos.wk
        exact (Division.rem_add_mul (a₀ * a₀) d (K₀ * K₀ * u)).eqSymm.eqTrans
          ((congrAp2 remF halg.eqSymm (.eqRefl d)).eqTrans hsum_neg)
      have hrb_neg_prod := rb_eq_one_of_sq_mod_sg hd.wk hmod
      have hpm1 : Γ₂ ⊢[PRAAx] pred d ≐ succ (pred (pred d)) := pred_pos hd.wk.andE₁
      have hcp : Γ₂ ⊢[PRAAx] gcd d (pred d) ≐ one :=
        gcd_comm_one hd_pos.wk (unit_of_lt hd.wk hpm1 (Common.pred_lt hd_pos.wk))
      have hrb_m1 : Γ₂ ⊢[PRAAx] rb d (pred d) ≐ one :=
        rb_of_sign_zero ((minus_one_law hd.wk hodd.wk).eqTrans hhalf.wk)
      have hmul_m1 := rb_mul hd.wk hodd.wk hpm1 (pos_of_gcd_prime_one_sg hd.wk hcopK2u.wk) hcp hcopK2u.wk
      exact (eq_of_eqb ((Mobius.congrEqb' hrb_m1.eqSymm (.eqRefl _)).eqTrans
        (hmul_m1.eqSymm.eqTrans hrb_neg_prod))).eqSymm
  have hmul_rb := rb_mul hd hodd (pos_of_gcd_prime_one_sg hd hcopK2) (pos_of_gcd_prime_one_sg hd hu) hcopK2 hu
  exact (eq_of_eqb ((Mobius.congrEqb' hrb_sq.eqSymm (.eqRefl _)).eqTrans (hmul_rb.eqSymm.eqTrans hrb_prod))).eqSymm

private theorem inst2_legendreNormTag_sg (d u : PTm 1) :
    inst2 (legendreNormTag d) u (var 0) = rb d u := by
  have hsub : (fun _ : Fin 1 => (var 0 : PTm 1)) = Syn.var := by
    funext i; rw [Fin.eq_zero i]
  simp [inst2, legendreNormTag, Syn.subst_shift, hsub, Syn.subst_id]

/-- `legendreNormTag d` (`u ↦ rb d u`) is a `NormTag` on `realBasis c` (`prime d`, `d = 4c + 1`). -/
theorem realQuadratic_normTag (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    NormTag M x (realBasis c) two d (legendreNormTag d) where
  principal := fun {u} hcop ⟨Y, iY, hnorm⟩ => by
    rw [inst2_legendreNormTag_sg, inst2_legendreNormTag_sg]
    ipra_derive [hd, disc, hcop, iY, hnorm]
    have hpar := disc_parities_one disc
    have hq := realQuadratic_four_mul_norm_cases disc iY
    have heq : _ ⊢[PRAAx]
        (zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) ≐
          d * (zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
            zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero))) + two * two * u) ⋎
        (d * (zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
            zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero))) ≐
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) + two * two * u) :=
      .orE hq
        (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl (two * two)) hnorm.wk.eqSymm))))
        (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl (two * two)) hnorm.wk.eqSymm))))
    exact (indef_quad_form_rb_one_of_scaled hd hpar.andE₁ hpar.andE₂ Common.one_le_two hcop heq).eqTrans
      (rb_one_of_prime_sg hd).eqSymm
  mul_iff := fun {u v w} hu hv hw => by
    rw [inst2_legendreNormTag_sg, inst2_legendreNormTag_sg, inst2_legendreNormTag_sg, inst2_legendreNormTag_sg]
    constructor
    · intro h; ipra_derive [hd, disc, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd (disc_parities_one disc).andE₁ hu hv hw).mp h
    · intro h; ipra_derive [hd, disc, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd (disc_parities_one disc).andE₁ hu hv hw).mpr h

/-- `legendreNormTag d` is a `NormTag` on the maximal overorder of `realQuadraticOrderProgram c d`
(`prime d`, `d = 4c + 1`). -/
theorem realQuadratic_enlarged_normTag (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    NormTag M x p.enlarged.E two d (legendreNormTag d) where
  principal := fun {u} hcop ⟨X, iX, hnorm⟩ => by
    rw [inst2_legendreNormTag_sg, inst2_legendreNormTag_sg]
    ipra_derive [hd, disc, hcop, iX, hnorm]
    let p := realQuadraticOrderProgram c d
    have hpar := disc_parities_one disc
    have hord : _ ⊢[PRAAx] orderData p.E p.e p.d p.D := realQuadratic_orderData hd disc
    have hb := OrderProgram.basis_data (p := p) hord
    let Y := matMul p.basis X two two one
    have iY := integer_mul hb.andE₁ iX
    have hbn : _ ⊢[PRAAx] norm (realBasis c) two Y ≐ (p.denom * p.denom) * u :=
      ((OrderProgram.basis_norm (p := p) X hord iX).eqTrans (congrMul (.eqRefl _) hnorm.eqSymm)).eqTrans
        (congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring :
          _ ⊢[PRAAx] pw p.denom two ≐ p.denom * p.denom) (.eqRefl u))
    have hq := realQuadratic_four_mul_norm_cases disc iY
    have hK_pos : ([prime d, d ≐ two * two * c + one, gcd d u ≐ one, integerRect X two one,
        u ≐ norm p.enlarged.E two X]) ⊢[PRAAx] le one (two * p.denom) :=
      Common.one_le_mul two p.denom Common.one_le_two (classDenominator_pos p.d p.D)
    have hscaled : _ ⊢[PRAAx] two * two * norm (realBasis c) two Y ≐
        (two * p.denom) * (two * p.denom) * u :=
      (congrMul (.eqRefl (two * two)) hbn).eqTrans (by ipra_ring)
    have heq : _ ⊢[PRAAx]
        (zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) ≐
          d * (zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
            zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero))) +
            (two * p.denom) * (two * p.denom) * u) ⋎
        (d * (zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
            zabs (numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero))) ≐
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) *
          zabs (ZT.ofNat two * numeratorOf (GaussianPolynomialDeterminantTerms.cell Y zero zero) +
            numeratorOf (GaussianPolynomialDeterminantTerms.cell Y one zero)) +
            (two * p.denom) * (two * p.denom) * u) :=
      .orE hq
        (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hscaled.wk)))
        (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hscaled.wk)))
    exact (indef_quad_form_rb_one_of_scaled hd hpar.andE₁ hpar.andE₂ hK_pos hcop heq).eqTrans
      (rb_one_of_prime_sg hd).eqSymm
  mul_iff := fun {u v w} hu hv hw => by
    rw [inst2_legendreNormTag_sg, inst2_legendreNormTag_sg, inst2_legendreNormTag_sg, inst2_legendreNormTag_sg]
    constructor
    · intro h; ipra_derive [hd, disc, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd (disc_parities_one disc).andE₁ hu hv hw).mp h
    · intro h; ipra_derive [hd, disc, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd (disc_parities_one disc).andE₁ hu hv hw).mpr h

/-- Automatic `ProductCongruence` on `(realQuadraticOrderProgram c d).enlarged` at
`k := d * classDenominator two p.enlarged.D`. -/
theorem realQuadratic_auto_normTags_productCongruence (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    (p.enlarged.normTags seedOrderProgram.enlarged (legendreNormTag d) ν two k).ProductCongruence M x k := by
  intro p k ν
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  intro a u v ha hu hv heq
  exact (realQuadratic_relativeNorm M x hd disc).product_congruence
    (realQuadratic_enlarged_normTag M x hd disc) pres hdk ha hu hv heq

end RealQuadraticNormTag

-- ============================================================================
-- Section 3: QR flip, Gauss's single-genus theorem for `𝒪_d`, and all odd primes
-- ============================================================================

section RealQuadraticSingleGenus

private theorem embedOver_posSquare {p : OrderProgram} {W d₀ : PTm 1} {Δ : List (Fm PTm 1)}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (iW : Δ ⊢[PRAAx] integerRect W p.d one)
    (sqW : Δ ⊢[PRAAx] matEq (algMul p.E p.d W W) (scaleMat (natCode d₀) p.e p.d one) p.d one) :
    Δ ⊢[PRAAx] matEq (algMul p.enlarged.E p.d (embedOver p W) (embedOver p W))
      (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one := by
  have hemb_WW := embedOver_spec ord (integer_product ord.andE₂.andE₁ iW iW)
  have hemb_sc := embedOver_spec ord (integer_scale d₀ ord.andE₂.andE₂.andE₁)
  have h1 := matEq_symm (embedOver_mul ord iW iW)
  have h3 := embedOver_scale d₀ ord ord.andE₂.andE₂.andE₁
  have f := OrderProgram.basis_data (p := p) ord
  have hprod_eq := RationalKernelProduct.cancel_left f.andE₂.andE₁ (ipra_chain matEq_trans [
    hemb_WW.andE₂,
    scaleMat_congr_matEq (rationalEq_refl _) sqW,
    matEq_symm hemb_sc.andE₂])
  exact matEq_trans h1 (matEq_trans hprod_eq h3)

/-- Evaluating a supported `PosSquareWitness` (`W² = d·e`) at a degree-1 prime kernel over
an odd prime `m > d` with `prime d` and `d = 4c + 1` yields `rb d m = 1` unconditionally. -/
theorem rb_d_one_of_posSquareWitness {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m c d : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hdm : lt d m ∈ theory M x)
    (k : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hw : Supported (theory M x) (fun Γ => PosSquareWitness Γ p.E p.e p.d d)) :
    (rb d m ≐ one) ∈ theory M x := by
  obtain ⟨Γ₀, u₀, W, hWi, hWsq⟩ := hw.obtain_context
  have iW : integerRect W p.d one ∈ theory M x := of_derivation u₀ hWi
  have sqW : matEq (algMul p.E p.d W W) (scaleMat (natCode d) p.e p.d one) p.d one ∈ theory M x :=
    of_derivation u₀ hWsq
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  let We := embedOver p W
  have iWe : integerRect We p.d one ∈ theory M x := ipra_fact [ord, iW] => (embedOver_spec ord iW).andE₁
  have hsq_e : matEq (algMul p.enlarged.E p.d We We) (scaleMat (natCode d) p.enlarged.e p.d one) p.d one
      ∈ theory M x := ipra_fact [ord, iW, sqW] => embedOver_posSquare ord iW sqW
  let r := kernelEval p.enlarged.E p.enlarged.e p.d T m We
  have hmul := kernelEval_mul ordE hm k hdeg iWe iWe
  have hK := ipra_fact [ordE, hm, it := k.integral] =>
    kernel_full ordE (order_ideal ordE) it (le_of_lt hm.andE₁)
  have iWW := ipra_fact [ordE, iWe] => integer_product ordE.andE₂.andE₁ iWe iWe
  have iSc := ipra_fact [ordE] => integer_scale d ordE.andE₂.andE₂.andE₁
  have hcode : (RationalCosetCode.code (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d
      (algMul p.enlarged.E p.d We We) ≐
    RationalCosetCode.code (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d
      (scaleMat (natCode d) p.enlarged.e p.d one)) ∈ theory M x :=
    ipra_fact [ordE, hK, iWW, iSc, hsq_e] =>
      RationalCosetCode.code_eq_of_difference hK.andE₁ hK.andE₂.andE₁ ordE.andE₂.andE₂.andE₂.andE₂
        iWW iSc (RationalIntegralBlocks.integer_zero p.d one)
        (ipra_chain matEq_trans [
          matSub_congr_matEq hsq_e (matEq_refl _ p.d one),
          RationalMatrixTraceAndProjectors.matSub_self _ p.d one,
          matEq_symm (RationalBlockTriangular.matMul_zero_right p.d p.d one _)])
  have h1 := kernelEval_eq_rem_of_code ordE hm k hdeg iWW hcode
  have hmod : (rem (r * r) m ≐ rem d m) ∈ theory M x :=
    ipra_fact [hmul, h1] => hmul.eqSymm.eqTrans h1
  have hrb_md : (rb m d ≐ one) ∈ theory M x := ipra_fact [hm, hmod] => rb_eq_one_of_sq_mod_sg hm hmod
  ipra_derive [hd, disc, hm, hdm, hrb_md]
  have hp := disc_parities_one disc
  have hgt2 : _ ⊢[PRAAx] lt two m := lt_of_le_of_lt hd.andE₁ hdm
  have hne2 : _ ⊢[PRAAx] neg (m ≐ two) :=
    .impI (lt_irrefl two _ (lt_congr (.eqRefl two) Prf.hyp0 hgt2.wk))
  have hoddm := odd_of_prime_ne_two hm hne2
  have hne : _ ⊢[PRAAx] neg (m ≐ d) :=
    .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 hdm.wk))
  have A : _ ⊢[PRAAx] assumptions d m := .andI hd (.andI hm (.andI hp.andE₁ (.andI hoddm (Order.ne_symm hne))))
  have hrec := qr_equal_left A hp.andE₂
  have hsm0 : _ ⊢[PRAAx] signBit m d ≐ zero :=
    (sign_eq m d).eqTrans ((congrMonus (.eqRefl one) hrb_md).eqTrans (monus_self one))
  exact rb_of_sign_zero (hrec.eqTrans hsm0)

private theorem realQuadratic_hzero {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + d) m ∈ theory M x →
      let c_img := p.enlarged.tagImage F G
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x := by
  intro p k ν F G T W' R' m H' A' U' L' hkern hpair hpm hdeg hm_ge
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hdm : lt d m ∈ theory M x :=
    ipra_fact [hm_ge] => lt_of_lt_of_le (le_of_eq_add (d := one) (by ipra_ring)) hm_ge
  have hcopm : (gcd d m ≐ one) ∈ theory M x := by
    ipra_derive [hd, hpm, hdm]
    have hp1 := Common.pos_of_one_le (le_of_lt hpm.andE₁)
    have hd1 := Common.pos_of_one_le (le_of_lt hd.andE₁)
    exact gcd_comm_one hd1 (gcd_comm_one hp1 (unit_of_lt hpm hd1 hdm))
  have hw : Supported (theory M x) (fun Γ => PosSquareWitness Γ p.E p.e p.d d) :=
    (Supported.fact disc).map fun disc' => PosSquareWitness.realQuadratic disc'
  have hlegm := rb_d_one_of_posSquareWitness p hord hd disc hpm hdm hkern hdeg hw
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat two) two T m) ∈ theory M x :=
    ipra_fact [hpm, hdeg] => AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hcopdeg : (gcd d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x :=
    ipra_fact [hcopm, hdeg] => (Gcd.congrGcd (.eqRefl d) hdeg).eqTrans hcopm
  have hlegdeg : (rb d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hlegm, hdeg]
    unfold rb Foundations.BoundedReflection.exB Foundations.BoundedReflection.allB
    exact (congrMonus (.eqRefl one) (congrAp2 (prodF _) (.eqRefl d) (Common.congrPairT (.eqRefl d) hdeg))).eqTrans hlegm
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  have hval : (inst2 (legendreNormTag d) (kernelDegree p.enlarged.E (identityMat two) two T m) (var 0) ≐
      inst2 (legendreNormTag d) one (var 0)) ∈ theory M x := by
    rw [inst2_legendreNormTag_sg, inst2_legendreNormTag_sg]
    exact ipra_fact [hd, hlegdeg] => hlegdeg.eqTrans (rb_one_of_prime_sg hd).eqSymm
  exact CyclicInclusion.prime_kernel_zero_over_rankOne
    (realQuadratic_cyclicInclusion M x hd disc) rfl
    (realQuadratic_enlarged_normTag M x hd disc) pres hdk hpair hpdeg hcopdeg hval

/-- Exact cardinality `one` on the joint Legendre-symbol and relative-norm image of
`𝒪_d = ℤ[(1 + √d)/2]` (`prime d`, `d = 4c + 1`), independent of class number `h(d)`. -/
theorem realQuadratic_tagImage_card_eq_one {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((p.enlarged.tagImage F G).card ≐ one) ∈ theory M x := by
  intro p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : (p.enlarged.tagImage F G).ProductCongruence M x k :=
    realQuadratic_auto_normTags_productCongruence M x hd disc
  exact (orderProgram_tagImage_card_eq_one_of_primeKernel_zero (B := d)
    hord pres cong (realQuadratic_hzero hd disc)).1

/-- **Gauss's Single-Genus Theorem for real quadratic `𝒪_d` (`prime d`, `d = 4c + 1`)**:
every active ideal class of `p.enlarged` has Legendre norm tag `rb d · = 1`. -/
theorem realQuadratic_all_active_legendre_one {M : PRAModel} {x : M.V} {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (realQuadraticOrderProgram c d).enlarged.Active M x a) :
    let p := realQuadraticOrderProgram c d
    let k := d * classDenominator two p.enlarged.D
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    (inst2 F a (var 0) ≐ one) ∈ theory M x := by
  intro p k F
  let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
    (projection two one) two
  let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hord_e := (OrderProgram.enlarged_maximal (p := p) hord).data
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : (p.enlarged.tagImage F G).ProductCongruence M x k :=
    realQuadratic_auto_normTags_productCongruence M x hd disc
  have hall := (orderProgram_tagImage_card_eq_one_of_primeKernel_zero (B := d)
    hord pres cong (realQuadratic_hzero hd disc)).2 ha
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  have t := realQuadratic_enlarged_normTag M x hd disc
  have hid_full := ipra_fact [hord_e] => order_ideal hord_e
  have hcop1 : (gcd d (weight (identityMat two) two) ≐ one) ∈ theory M x := by
    ipra_derive []; ipra_rw [RationalCosetCode.weight_id two] using [Gcd.congrGcd]
    exact DiophantineNumberTheory.Coprime.coprime_one d
  have hp1_raw := t.index pres hord_e hdk hid_full hcop1
  have hrb1 : (rb d one ≐ one) ∈ theory M x := ipra_fact [hd] => rb_one_of_prime_sg hd
  have hF_princ : (inst2 F (p.enlarged.tagImage F G).principal (var 0) ≐ one) ∈ theory M x := by
    rw [inst2_legendreNormTag_sg] at hp1_raw
    have hw_rb : (rb d (weight (identityMat two) two) ≐ rb d one) ∈ theory M x := by
      ipra_derive []
      unfold rb Foundations.BoundedReflection.exB Foundations.BoundedReflection.allB
      exact congrMonus (.eqRefl one) (congrAp2 (prodF _) (.eqRefl d)
        (Common.congrPairT (.eqRefl d) (RationalCosetCode.weight_id two)))
    exact ipra_fact [hp1_raw, hw_rb, hrb1] => hp1_raw.eqTrans (hw_rb.eqTrans hrb1)
  exact ipra_fact [hF := hall.2.1, hF_princ] => hF.eqTrans hF_princ

/-- Exact linear (exponent-`one`) two-sided Dedekind-zeta Euler sandwich on
`upperTable` of `𝒪_d = ℤ[(1 + √d)/2]` (`prime d`, `d = 4c + 1`) for every `L ≥ 1`. -/
theorem realQuadratic_zeroLabel_euler_sandwich_one {M : PRAModel} {x : M.V} {c d L : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    let p := realQuadraticOrderProgram c d
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    let c_img := p.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (L * denominator g N (var 0))
       (lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D d * weight g W₀ N (var 0))
      ∈ theory M x ∧
    le (weight g W₀ N (var 0))
       (upperCoefficient p.enlarged.e p.enlarged.d p.enlarged.D c_img.card * L * denominator g N (var 0))
      ∈ theory M x := by
  intro p k ν F G c_img H b g N W₀
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => realQuadratic_orderData hd disc
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : c_img.ProductCongruence M x k :=
    realQuadratic_auto_normTags_productCongruence M x hd disc
  exact orderProgram_zeroLabel_euler_sandwich_one (B := d) hord pres cong hL (realQuadratic_hzero hd disc)

/-- **Unified All-Odd-Prime Single-Genus & Linear Dedekind-Zeta Euler Sandwich Theorem**:
for **every** odd prime `d` (either `d ≡ 1 (mod 4)`, real quadratic `𝒪_d`, or
`d ≡ 3 (mod 4)`, imaginary quadratic `𝒪_{-d}`) and every `L ≥ 1`, there exists a
valid dimension-`2` fundamental quadratic `OrderProgram` `p` whose joint
Legendre-symbol × relative-norm tag image has exact cardinality `1`, assigns Legendre
norm tag `rb d · = 1` to **every** active ideal class, and satisfies the exact linear
(exponent-`1`) two-sided Dedekind-zeta Euler sandwich on `upperTable` at cutoff `B := d`. -/
theorem oddPrime_fundamentalQuadratic_singleGenus_and_euler_sandwich_one
    {M : PRAModel} {x : M.V} {d L : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    ∃ p : OrderProgram,
      p.d = two ∧
      orderData p.E p.e p.d p.D ∈ theory M x ∧
      (let k := d * classDenominator two p.enlarged.D
       let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
         (projection two one) two
       let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
       let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
       let c_img := p.enlarged.tagImage F G
       let H := pw two L
       let b := upperTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D c_img.card L
       let g := (b.orderedRows H).degreeTail
       let N := b.orderedCount H one
       let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
       (c_img.card ≐ one) ∈ theory M x ∧
       (∀ {a : PTm 1}, p.enlarged.Active M x a → (inst2 F a (var 0) ≐ one) ∈ theory M x) ∧
       le (L * denominator g N (var 0))
          (lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D d * weight g W₀ N (var 0))
         ∈ theory M x ∧
       le (weight g W₀ N (var 0))
          (upperCoefficient p.enlarged.e p.enlarged.d p.enlarged.D c_img.card * L * denominator g N (var 0))
         ∈ theory M x) := by
  have hor := Foundations.GeneratedModels.mem_or_iff.mp (ipra_fact [hodd] => odd_mod_four_cases hodd)
  rcases hor with h1 | h3
  · let c := quo d (two * two)
    refine ⟨realQuadraticOrderProgram c d, rfl,
      ipra_fact [hd, h1] => realQuadratic_orderData hd h1,
      realQuadratic_tagImage_card_eq_one hd h1,
      fun ha => realQuadratic_all_active_legendre_one hd h1 ha,
      realQuadratic_zeroLabel_euler_sandwich_one hd h1 hL⟩
  · let c := succ (quo d (two * two))
    refine ⟨traceToOrderProgram (RationalQuadratic.certificate c d) c, rfl,
      ipra_fact [h3] => quadraticCertificate_orderData h3,
      quadratic_tagImage_card_eq_one hd h3,
      fun ha => quadratic_all_active_legendre_one hd h3 ha,
      quadratic_zeroLabel_euler_sandwich_one hd h3 hL⟩

end RealQuadraticSingleGenus

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
