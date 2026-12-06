import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingUniformResidual
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianApproximateDeterminantConjugation

/-! # The original norm against the product of sampled embedding values

The original sampled root list gives both the Vandermonde matrix and
the literal list of scalar embedding values. A reciprocal bound for the
Vandermonde determinant cancels it from the determinant comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingNormResidual

open_ipra
open GaussianApproximateDeterminantConjugation (reciprocalBound determinant_error_of_entry_distances)
open GaussianCharacteristicFactorBounds (entryBounds)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (canonical canonical_congr horner_canonical positive_product)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianScalarListedDiagonal (listBody diagonal_product diagonal_triangular)
open GaussianScalarTriangularDeterminant (triangular_det)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal
  (sampledValues sampled_values_length sampled_value_at embeddingDiagonal subst_sampledValues)
open RationalMonicEmbeddingUniformResidual (rootRows actual_embedding_entry_distances)
open RationalMonicScalarNorm (embeddedMatrix norm norm_embedding)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

theorem sampled_values_canonical (G m L : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (sampledValues G m L) := by
  refine .allI (.impI ?_)
  let d := length (sampledValues (Syn.shift G) (Syn.shift m) (Syn.shift L))
  let Δ := lt (var 0) d :: Γ.map Fm.shift
  have inRange : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) :=
    lt_congr (.eqRefl _) (sampled_values_length _ _ _) Prf.hyp0
  have cap := canonical_congr (sampled_value_at (Syn.shift G) (Syn.shift m) (Syn.shift L) (var 0) inRange)
    (horner_canonical _ _ _)
  simpa only [d, Δ, canonicalCoefficients, Syn.shift, subst_sampledValues,
    Foundations.SequenceComposition.subst_length] using cap

/-- Compare the actual rational norm with the product of the original
scalar values computed on the same cofinally refinable embedding list. -/
theorem norm_against_sampled_embedding_product (F G m L R A B M K : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B)
    (hInv : Γ ⊢[PRAAx] reciprocalBound (W L m) m K)
    (hLeft : Γ ⊢[PRAAx] entryBounds (matrixProduct (W L m) (embeddedMatrix F G m) m) m M)
    (hRight : Γ ⊢[PRAAx] entryBounds (matrixProduct (embeddingDiagonal G m L) (W L m) m) m M) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    Γ ⊢[PRAAx] distanceBounded (embed (norm F G m)) (qprod listBody m (sampledValues G m L))
      ((sensitivity m M*(A*size C R m))*K) (B*denominator C) := by
  let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
  let X := sampledValues G m L
  let D := embeddingDiagonal G m L
  let E := W L m
  have den := positive_product _ _ hB (denominator_positive (Γ := Γ) C)
  have entries := actual_embedding_entry_distances F G m L R A B h hs hR hB rows
  have error := determinant_error_of_entry_distances (embeddedMatrix F G m) D E m M (A*size C R m)
    (B*denominator C) K hInv den hLeft hRight entries
  have exactProduct := (triangular_det (Γ := Γ) D m (diagonal_triangular X m)).eqTrans
    (diagonal_product X m (sampled_values_length G m L) (sampled_values_canonical G m L))
  exact distance_congr (norm_embedding F G m).eqSymm exactProduct (.eqRefl _) (.eqRefl _) error

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingNormResidual
