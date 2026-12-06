import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarListedDiagonal

/-! # The actual diagonal of the sampled monic embedding values

The selected list of approximate roots also determines the diagonal
in the approximate conjugation of the original multiplication matrix.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal

open_ipra
open GaussianMonicSplitNorm (valuesData valuesBody value_body_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator)
open GaussianScalarListedDiagonal (diagonal)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows weighted_norm_matrix_residual)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

def sampledValues (G m L : PTm n) : PTm n :=
  Foundations.MasterCertificate.sequence valuesBody m (valuesData (coefficientRows G m) m (embed scalarZero) L)

def embeddingDiagonal (G m L : PTm n) : PTm n := diagonal (sampledValues G m L) m

ipra_subst sampledValues
ipra_subst embeddingDiagonal

theorem sampled_values_length (G m L : PTm n) : Γ ⊢[PRAAx] length (sampledValues G m L) ≐ m :=
  Foundations.MasterCertificate.sequence_length _ _ _

theorem sampled_value_at (G m L r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (sampledValues G m L) r ≐ evaluate (values (coefficientRows G m) m (embed scalarZero)) (entry L r) :=
  (Foundations.MasterCertificate.sequence_decode valuesBody hr).eqTrans (value_body_at _ _ _ _ _)

/-- The two actual matrix products have the same finite-coordinate
residual as the original monic evaluation. -/
theorem embedding_diagonal_residual (F G m L r j R A B : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m)
    (hy : Γ ⊢[PRAAx] bounded (entry L r) R one) (hB : Γ ⊢[PRAAx] le one B)
    (hRoot : Γ ⊢[PRAAx] bounded (evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) (entry L r)) A B) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    Γ ⊢[PRAAx] distanceBounded
      (cell (matrixProduct (embeddingDiagonal G m L) (W L m) m) r j)
      (cell (matrixProduct (W L m) (embeddedMatrix F G m) m) r j)
      (A*size C R j) (B*denominator C) := by
  have read := (GaussianScalarListedDiagonal.left_action (sampledValues G m L) m (W L m) r j hr hj).eqTrans
    (qmul_congr (sampled_value_at G m L r hr) (.eqRefl _))
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (weighted_norm_matrix_residual F G m L r j R A B h hs hr hj hy hB hRoot)

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal
