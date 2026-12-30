import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.LogSignCancellationAndBoxCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalGaussianQuadratic
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegerRows
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicApproximateEmbeddingNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerConstant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLinearDomain
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicModel
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalQuotientInputs
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.ApproxNormAndCompanionBudgets

/-! # Approximate-norm triangularization and companion-matrix certificates

Zero-`GRH` module extending `LogSignCancellationAndBoxCertificates` with:
1. Approximate-triangularization norm bounds and cleared cross-bounds
   (`approx_norm_bounded`, `approx_norm_cross_bound`) via
   `RationalMonicApproximateEmbeddingNorm`.
2. Euler-constant nonvanishing and full-rank tests
   (`euler_element_nonzero_norm`, `euler_element_full_rank`) via
   `RationalMonicEulerConstant` (canonical namespace `TerminalEulerConstant`).
3. Linear-domain nonvanishing/regularity (`linear_nonzero_norm_and_regular`),
   model-level domain criterion (`model_domain_of_occurrences`), outer-factor
   quotient products (`outer_and_quotient_of_product`), split reciprocal-pair
   and normalized integral quotient inputs (`weighted_reciprocal_pair_of_split`,
   `normalized_integral_rows_of_unit`), Gaussian quadratic reflection/root
   (`gaussian_quadratic_conjugation_and_root`), and integer-row closure
   (`integer_rows_constant_and_signed_affine`).

Structured into two namespaces matching Waves 25–57:
1. `LeanProofs.IPRA.Analysis.ApproxNormAndCompanionCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ApproxNormAndCompanionCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianApproximateDeterminantConjugation
  (input reciprocalBound)
open _root_.LeanProofs.IPRA.Analysis.GaussianArctangentCayleyValues (imaginaryPoint)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicSensitivity (sensitivity)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (bounded_radius_mono)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_triangle_common_factor)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qzero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarTriangularDeterminant
  (diagonalProduct triangular)
open _root_.LeanProofs.IPRA.Analysis.MetricTactics
  (bounded_of_distance_zero distance_zero_of_bounded)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (negative)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (divide reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianQuadratic
  (conjugation_bound reflection root)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicAction
  (action integer_affine_natural integer_affine_negative integer_constant
   outer_nonzero quotientList quotient_list_of_product)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicApproximateEmbeddingNorm (norm_product_error)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDomain (domain full linear_domain)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (arg liveFactors nonzero_norm norms regular_of_live shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicModel (domain_of_coefficients occurs)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicRepresentation (regular)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embeddedMatrix multiplicationMatrix)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (normalized)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGaussianEmbedding (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalSquareComposition (mul same)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets
  (le_triangle_radius_cross one_le_mul_mul_one zle_add_le_neg_add_of_bounds)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open _root_.LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Bound `embed (norm F G m)` from an approximate triangularization and diagonal product cap. -/
theorem approx_norm_bounded (F G D E m B P Q L U_D V_D U_t V_t : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hVD : Γ ⊢[PRAAx] le one V_D) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hE : Γ ⊢[PRAAx] reciprocalBound E m L) (hD : Γ ⊢[PRAAx] triangular D m)
    (hin : Γ ⊢[PRAAx] input (embeddedMatrix F G m) D E m B P Q)
    (hdiag : Γ ⊢[PRAAx] bounded (diagonalProduct D m) U_D V_D)
    (hcross : Γ ⊢[PRAAx] le ((((sensitivity m B * P) * L) * V_D + U_D * Q) * V_t)
      (U_t * (Q * V_D))) :
    Γ ⊢[PRAAx] bounded (embed (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F G m))
      U_t V_t := by
  have herr := norm_product_error F G D E m B P Q L hE hD hin
  have herr' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] Q ≐ Q * one) herr
  have h0 := distance_zero_of_bounded hVD hdiag
  have h0' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] V_D ≐ V_D * one) h0
  have htri := distance_triangle_common_factor
    (embed (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F G m))
    (diagonalProduct D m) qzero
    ((sensitivity m B * P) * L) Q U_D V_D one hQ hVD (le_refl one) herr' h0'
  have hden := one_le_mul_mul_one Q V_D hQ hVD
  exact bounded_radius_mono _ _ _ _ _ hden hVt
    (le_triangle_radius_cross ((sensitivity m B * P) * L) Q U_D V_D U_t V_t hcross)
    (bounded_of_distance_zero hden htri)

/-- 2. Cleared cross-bound on `norm F G m` from an approximate triangularization. -/
theorem approx_norm_cross_bound (F G D E m B P Q L U_D V_D U_t V_t bot top : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hVD : Γ ⊢[PRAAx] le one V_D) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hE : Γ ⊢[PRAAx] reciprocalBound E m L) (hD : Γ ⊢[PRAAx] triangular D m)
    (hin : Γ ⊢[PRAAx] input (embeddedMatrix F G m) D E m B P Q)
    (hdiag : Γ ⊢[PRAAx] bounded (diagonalProduct D m) U_D V_D)
    (hcross : Γ ⊢[PRAAx] le ((((sensitivity m B * P) * L) * V_D + U_D * Q) * V_t)
      (U_t * (Q * V_D)))
    (hstep : Γ ⊢[PRAAx] le (U_t * bot) (top * V_t)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F G m)) * bot)
      (top * denominatorOf
        (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F G m)) :=
  cross_bound _ U_t V_t bot top hVt
    (approx_norm_bounded F G D E m B P Q L U_D V_D U_t V_t hQ hVD hVt hE hD hin hdiag hcross)
    hstep

/-- 3. Nonvanishing of the norm of the Euler-derivative element from a single coefficient. -/
theorem euler_element_nonzero_norm (F P m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (field : Γ ⊢[PRAAx] domain F m)
    (h : Γ ⊢[PRAAx] neg (embed (entry P (pred m)) ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm
      F (TerminalEulerRows.element P m) m) :=
  nonzero_norm F _ m hm len hf
    (TerminalEulerRows.shape P m) field
    (TerminalEulerConstant.nonzero P m hm h)

/-- 4. Full rank of the multiplication matrix of the Euler-derivative element from a single coefficient. -/
theorem euler_element_full_rank (F P m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (field : Γ ⊢[PRAAx] domain F m)
    (h : Γ ⊢[PRAAx] neg (embed (entry P (pred m)) ≐ qzero)) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix
      F (TerminalEulerRows.element P m) m) m :=
  full F _ m hm len hf
    (TerminalEulerRows.shape P m) field
    (TerminalEulerConstant.nonzero P m hm h)

/-- 5. Joint norm nonvanishing and family regularity in the linear monic quotient (`m = 1`). -/
theorem linear_nonzero_norm_and_regular (F A N_fam x_fam : PTm n) (f_fam : PTm 2)
    (len : Γ ⊢[PRAAx] length F ≐ one) (hf : Γ ⊢[PRAAx] rowShape F one zero)
    (ha : Γ ⊢[PRAAx] rowShape A one zero)
    (nz : Γ ⊢[PRAAx] neg (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientKernel.zeroAt A one))
    (hs : Γ ⊢[PRAAx] shapes f_fam one N_fam x_fam)
    (hlive : Γ ⊢[PRAAx] liveFactors f_fam one N_fam x_fam) :
    Γ ⊢[PRAAx] nonzero (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F A one) ⋏
      _root_.LeanProofs.IPRA.Analysis.RationalProductValues.regular
        (norms f_fam) N_fam (arg F one x_fam) := by
  have dom := linear_domain len hf
  exact .andI (nonzero_norm F A one (le_refl one) len hf ha dom nz)
    (regular_of_live (le_refl one) len hf dom hs hlive)

/-- 6. Model-level integral-domain criterion from nonzero coefficient occurrences. -/
theorem model_domain_of_occurrences {M : PRAModel} {x : M.V}
    (g : Generated M x) (F m : PTm 1)
    (test : ∀ G H : PTm 1, rowShape G m zero ∈ theory M x → rowShape H m zero ∈ theory M x →
      occurs G m (theory M x) → occurs H m (theory M x) →
      occurs (_root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct.productRemainder F G H m) m
        (theory M x)) :
    domain F m ∈ theory M x :=
  domain_of_coefficients g F m test

/-- 7. Extract both outer-factor nonvanishing results and the quotient action identity from a product. -/
theorem outer_and_quotient_of_product (F X D G Z m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (hn : Γ ⊢[PRAAx] nonzero (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.element F D G Z m u) m)) :
    Γ ⊢[PRAAx]
      nonzero (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F D m) ⋏
      nonzero (_root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm.norm F Z m) ⋏
      same (action F X m)
        (mul (action F D m) (action F (RationalScalarRows.rows (quotientList F X D m) m) m) m) m := by
  have ho := outer_nonzero F D G Z m u hm len hf hd hg hz hn
  exact .andI ho.andE₁ (.andI ho.andE₂
    (quotient_list_of_product F D G Z m u X hm len hf hx hd hg hz hn))

/-- 8. Weighted reciprocal-pair companion rows from separate valuation bounds `v(w) ≤ -v(a)` and `v(d) ≤ -v(b)`. -/
theorem weighted_reciprocal_pair_of_split (p a b d w A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (hd : Γ ⊢[PRAAx] nonzero d) (hw : Γ ⊢[PRAAx] nonzero w)
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p w A m)
    (hw_le : Γ ⊢[PRAAx] zle (value p w) (-value p a))
    (hd_le : Γ ⊢[PRAAx] zle (value p d) (-value p b)) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p
      (divide (divide (reciprocal a) b) d) (RationalScalarRows.rows (normalized A m) m) m :=
  _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.reciprocal_pair hp ha hb hd hw src
    (zle_add_le_neg_add_of_bounds (value p w) (value p d) (value p a) (value p b) hw_le hd_le)

/-- 9. Integral normalized companion rows from unit-weighted local coefficients. -/
theorem normalized_integral_rows_of_unit (p B m : PTm n)
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p
      _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding.scalarOne B m) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion.rows p
      (RationalScalarRows.rows (normalized B m) m) m :=
  _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion.normalized_rows src

/-- 10. Combined Gaussian quadratic root identity and reflection-conjugation distance bound. -/
theorem gaussian_quadratic_conjugation_and_root (z A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (evaluate (TerminalEulerQuotient.original
      _root_.LeanProofs.IPRA.Analysis.RationalGaussianQuadratic.modulus two) z) A B) :
    Γ ⊢[PRAAx] evaluate (TerminalEulerQuotient.original
        _root_.LeanProofs.IPRA.Analysis.RationalGaussianQuadratic.modulus two) imaginaryPoint ≐ qzero ⋏
      distanceBounded (point (evaluate (coefficients reflection two) z)) z A B :=
  .andI root (conjugation_bound hB h)

/-- 11. Closure of integer companion rows under constants and positive/negative natural affine combinations. -/
theorem integer_rows_constant_and_signed_affine (A G H a m : PTm n)
    (hA : Γ ⊢[PRAAx] denominatorOf A ≐ one)
    (hG : Γ ⊢[PRAAx] CyclotomicRowsIntegerCompanion.integerRows G m zero)
    (hH : Γ ⊢[PRAAx] CyclotomicRowsIntegerCompanion.integerRows H m zero) :
    Γ ⊢[PRAAx]
      CyclotomicRowsIntegerCompanion.integerRows (constant A m) m zero ⋏
      CyclotomicRowsIntegerCompanion.integerRows
        (TerminalVacuumCyclotomicAffineRows.affineRows G H
          (_root_.LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName.fraction a one) m) m zero ⋏
      CyclotomicRowsIntegerCompanion.integerRows
        (TerminalVacuumCyclotomicAffineRows.affineRows G H
          (negative (_root_.LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName.fraction a one)) m) m zero :=
  .andI (integer_constant m hA)
    (.andI (integer_affine_natural a hG hH) (integer_affine_negative a hG hH))

#print axioms approx_norm_bounded
#print axioms approx_norm_cross_bound
#print axioms euler_element_nonzero_norm
#print axioms euler_element_full_rank
#print axioms linear_nonzero_norm_and_regular
#print axioms model_domain_of_occurrences
#print axioms outer_and_quotient_of_product
#print axioms weighted_reciprocal_pair_of_split
#print axioms normalized_integral_rows_of_unit
#print axioms gaussian_quadratic_conjugation_and_root
#print axioms integer_rows_constant_and_signed_affine

end LeanProofs.IPRA.Analysis.ApproxNormAndCompanionCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.ApproxNormAndCompanionCertificates (approx_norm_bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianApproximateDeterminantConjugation
  (input reciprocalBound)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicSensitivity (sensitivity)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarTriangularDeterminant
  (diagonalProduct triangular)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (embeddedMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets
  (le_cross_of_triangle_slack)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withMonicNormScalars` from approximate triangularizations of both norms. -/
theorem direct_approxNorm_norms (a : CorrectedGramData n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((((sensitivity m_G B_G * P_G) * L_G) * V_DG + U_DG * Q_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((((sensitivity m_Z B_Z * P_Z) * L_Z) * V_DZ + U_DZ * Q_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (Q_Z * V_DZ))) :
    Δ ⊢[PRAAx] (a.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict (norm F_G G_sc m_G) (norm F_Z Z_sc m_Z)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (approx_norm_bounded F_G G_sc D_G E_G m_G B_G P_G Q_G L_G U_DG V_DG _ _
      hQG hVDG hVG hEG hDG hinG hdiagG hcrossG)
    (approx_norm_bounded F_Z Z_sc D_Z E_Z m_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ _ _
      hQZ hVDZ hVZ hEZ hDZ hinZ hdiagZ hcrossZ)

/-- 13. Direct `logBound` on `a.withMonicNormScalars` from approximate triangularizations. -/
theorem direct_approxNorm_log (a : CorrectedGramData n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
     r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_sc m_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z Z_sc m_Z))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((((sensitivity m_G B_G * P_G) * L_G) * V_DG + U_DG * Q_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((((sensitivity m_Z B_Z * P_Z) * L_Z) * V_DZ + U_DZ * Q_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (Q_Z * V_DZ))) :
    Δ ⊢[PRAAx] logBound ((a.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict (norm F_G G_sc m_G) (norm F_Z Z_sc m_Z)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    (approx_norm_bounded F_G G_sc D_G E_G m_G B_G P_G Q_G L_G U_DG V_DG _ _
      hQG hVDG hVG hEG hDG hinG hdiagG hcrossG)
    (approx_norm_bounded F_Z Z_sc D_Z E_Z m_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ _ _
      hQZ hVDZ hVZ hEZ hDZ hinZ hdiagZ hcrossZ)

/-- 14. Direct `norms` on `a.withMonicNormScalars` with upper error slacks `E_err_G`, `E_err_Z`. -/
theorem direct_approxNorm_norms_of_slack (a : CorrectedGramData n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G E_err_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z E_err_Z U_DZ V_DZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hslackG : Δ ⊢[PRAAx] le ((sensitivity m_G B_G * P_G) * L_G) E_err_G)
    (hcrossG : Δ ⊢[PRAAx] le
      ((E_err_G * V_DG + U_DG * Q_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hslackZ : Δ ⊢[PRAAx] le ((sensitivity m_Z B_Z * P_Z) * L_Z) E_err_Z)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((E_err_Z * V_DZ + U_DZ * Q_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (Q_Z * V_DZ))) :
    Δ ⊢[PRAAx] (a.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).norms r
      (toGramRates b D (a.auxiliary r)) :=
  a.direct_approxNorm_norms
    F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
    F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hQG hVDG hEG hDG hinG hdiagG
    (le_cross_of_triangle_slack _ E_err_G U_DG Q_G V_DG _ _ hslackG hcrossG)
    hQZ hVDZ hEZ hDZ hinZ hdiagZ
    (le_cross_of_triangle_slack _ E_err_Z U_DZ Q_Z V_DZ _ _ hslackZ hcrossZ)

/-- 15. Direct `logBound` on `a.withMonicNormScalars` with upper error slacks `E_err_G`, `E_err_Z`. -/
theorem direct_approxNorm_log_of_slack (a : CorrectedGramData n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G E_err_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z E_err_Z U_DZ V_DZ
     r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_sc m_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z Z_sc m_Z))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hslackG : Δ ⊢[PRAAx] le ((sensitivity m_G B_G * P_G) * L_G) E_err_G)
    (hcrossG : Δ ⊢[PRAAx] le
      ((E_err_G * V_DG + U_DG * Q_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hslackZ : Δ ⊢[PRAAx] le ((sensitivity m_Z B_Z * P_Z) * L_Z) E_err_Z)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((E_err_Z * V_DZ + U_DZ * Q_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (Q_Z * V_DZ))) :
    Δ ⊢[PRAAx] logBound ((a.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_approxNorm_log
    F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
    F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    hQG hVDG hEG hDG hinG hdiagG
    (le_cross_of_triangle_slack _ E_err_G U_DG Q_G V_DG _ _ hslackG hcrossG)
    hQZ hVDZ hEZ hDZ hinZ hdiagZ
    (le_cross_of_triangle_slack _ E_err_Z U_DZ Q_Z V_DZ _ _ hslackZ hcrossZ)

/-- 16. All three factor `norms` for scaled split-buffer tables from approximate triangularizations. -/
theorem approxNormScaledSplit_norms (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((((sensitivity m_G B_G * P_G) * L_G) * V_DG + U_DG * Q_G) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum *
        (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((((sensitivity m_Z B_Z * P_Z) * L_Z) * V_DZ + U_DZ * Q_Z) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum *
        (Q_Z * V_DZ))) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_approxNorm_norms
    F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
    F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hQG hVDG hEG hDG hinG hdiagG hcrossG
    hQZ hVDZ hEZ hDZ hinZ hdiagZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables from approximate triangularizations. -/
theorem approxNormBinaryAddressed_norms (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G_aux : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
     F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hVDG : Δ ⊢[PRAAx] le one V_DG)
    (hEG : Δ ⊢[PRAAx] reciprocalBound E_G m_G L_G) (hDG : Δ ⊢[PRAAx] triangular D_G m_G)
    (hinG : Δ ⊢[PRAAx] input (embeddedMatrix F_G G_sc m_G) D_G E_G m_G B_G P_G Q_G)
    (hdiagG : Δ ⊢[PRAAx] bounded (diagonalProduct D_G m_G) U_DG V_DG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((((sensitivity m_G B_G * P_G) * L_G) * V_DG + U_DG * Q_G) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum * (Q_G * V_DG)))
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hVDZ : Δ ⊢[PRAAx] le one V_DZ)
    (hEZ : Δ ⊢[PRAAx] reciprocalBound E_Z m_Z L_Z) (hDZ : Δ ⊢[PRAAx] triangular D_Z m_Z)
    (hinZ : Δ ⊢[PRAAx] input (embeddedMatrix F_Z Z_sc m_Z) D_Z E_Z m_Z B_Z P_Z Q_Z)
    (hdiagZ : Δ ⊢[PRAAx] bounded (diagonalProduct D_Z m_Z) U_DZ V_DZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((((sensitivity m_Z B_Z * P_Z) * L_Z) * V_DZ + U_DZ * Q_Z) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum * (Q_Z * V_DZ))) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_sc m_G F_Z Z_sc m_Z).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.approxNormScaledSplit_norms B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    F_G G_sc m_G D_G E_G B_G P_G Q_G L_G U_DG V_DG
    F_Z Z_sc m_Z D_Z E_Z B_Z P_Z Q_Z L_Z U_DZ V_DZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hQG hVDG hEG hDG hinG hdiagG hcrossG
    hQZ hVDZ hEZ hDZ hinZ hdiagZ hcrossZ

#print axioms direct_approxNorm_norms
#print axioms direct_approxNorm_log
#print axioms direct_approxNorm_norms_of_slack
#print axioms direct_approxNorm_log_of_slack
#print axioms approxNormScaledSplit_norms
#print axioms approxNormBinaryAddressed_norms

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
