import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicVandermondeResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm

/-! # Approximate embedding rows of the actual rational norm matrix

The original rational matrix and the polynomial specialization
produce the same scalar values entry by entry. This preserves the
cofinal error estimate on their literal Vandermonde products.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicVandermondeResidual

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input matrix subst_input)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (evaluate)
open GaussianRationalMatrixFiniteSums
  (matrixProduct product_lookup scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator)
open GaussianScalarDeterminant (evaluatedTable evaluated_canonical scalar_cell_at)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed embed_canonical scalarZero subst_embed)
open RationalMonicScalarNorm (embeddedMatrix subst_embeddedMatrix embedded_matrix_matches_polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

def coefficientRows (F m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix F m one
def specializedMatrix (F G m : PTm n) : PTm n :=
  evaluatedTable (matrix (coefficientRows F m) (coefficientRows G m) m zero zero) m (embed scalarZero)

ipra_subst coefficientRows
ipra_subst specializedMatrix

theorem matrix_specialization_at (F G m r j : PTm n) (h : Γ ⊢[PRAAx] input F G m zero zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F G m) r j ≐ cell (specializedMatrix F G m) r j := by
  let A := embeddedMatrix F G m
  let B := specializedMatrix F G m
  have ha := GaussianRationalHorner.canonical_congr
    (RationalRowSpanGaussianEmbedding.matrix_lookup (RationalMonicScalarNorm.multiplicationMatrix F G m) m m r j hr hj)
    (embed_canonical _)
  have hb := evaluated_canonical (matrix (coefficientRows F m) (coefficientRows G m) m zero zero) m (embed scalarZero) r j hr hj
  have values := scalar_cell_at A B m r j (embedded_matrix_matches_polynomial F G m h) hr hj
  exact (recode_eq _ ha).eqSymm.eqTrans
    ((GaussianRationalValueEquality.recode_equal_of_equal_values _ _ values).eqTrans (recode_eq _ hb))

private theorem weighted_specialization_at (F G m E r j : PTm n) (h : Γ ⊢[PRAAx] input F G m zero zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct E (embeddedMatrix F G m) m) r j ≐ cell (matrixProduct E (specializedMatrix F G m) m) r j := by
  let x := scalarData E (embeddedMatrix F G m) r j
  let y := scalarData E (specializedMatrix F G m) r j
  have terms : Γ ⊢[PRAAx] termsEqual scalarBody scalarBody m x y := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] input (sh F) (sh G) (sh m) zero zero := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input, PTm.subst_zero] using h.shift.wk
    have js : Δ ⊢[PRAAx] lt (sh j) (sh m) := (Order.shift_lt hj).wk
    let A := embeddedMatrix (sh F) (sh G) (sh m)
    let B := specializedMatrix (sh F) (sh G) (sh m)
    have same := matrix_specialization_at (sh F) (sh G) (sh m) (var 0) (sh j) hs Prf.hyp0 js
    have eq := (scalar_body_at (Γ := Δ) (sh E) A (sh r) (sh j) (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) same).eqTrans (scalar_body_at (sh E) B (sh r) (sh j) (var 0)).eqSymm)
    simpa only [Δ, sh, A, B, x, y, Syn.shift, subst_scalarData, subst_embeddedMatrix, subst_specializedMatrix] using eq
  have compared : Γ ⊢[PRAAx]
      GaussianRationalMatrixFiniteSums.scalarDot E (embeddedMatrix F G m) m r j ≐
        GaussianRationalMatrixFiniteSums.scalarDot E (specializedMatrix F G m) m r j :=
    GaussianRationalFiniteSum.sum_congr_bounded _ _ m x y terms
  exact (product_lookup E (embeddedMatrix F G m) m r j hr hj).eqTrans
    (compared.eqTrans (product_lookup E (specializedMatrix F G m) m r j hr hj).eqSymm)

/-- The residual estimate now applies to the exact scalar matrix
whose determinant is the original rational norm. -/
theorem weighted_norm_matrix_residual (F G m L r j R A B : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m)
    (hy : Γ ⊢[PRAAx] bounded (entry L r) R one) (hB : Γ ⊢[PRAAx] le one B)
    (hRoot : Γ ⊢[PRAAx] bounded (evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) (entry L r)) A B) :
    let x := embed scalarZero
    let C := GaussianPolynomialMultiplicationResidualBound.leadingRows
      (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) x m
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalHorner.qmul (evaluate (values (coefficientRows G m) m x) (entry L r)) (cell (W L m) r j))
      (cell (matrixProduct (W L m) (embeddedMatrix F G m) m) r j) (A*size C R j) (B*denominator C) := by
  have input := RationalPolynomialMonicNorm.gaussian_input F G m zero zero h
  have error := GaussianMonicVandermondeResidual.weighted_stage_residual
    (coefficientRows F m) (coefficientRows G m) m zero zero (embed scalarZero) L r j R A B input hs hr hj hy hB hRoot
  exact distance_congr (.eqRefl _) (weighted_specialization_at F G m (W L m) r j h hr hj).eqSymm (.eqRefl _) (.eqRefl _) error

end LeanProofs.IPRA.Analysis.RationalMonicVandermondeResidual
