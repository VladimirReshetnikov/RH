import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicSplitNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationResidualBound

/-! # Actual Vandermonde product entries at approximate monic roots

Each exact row evaluation of the original multiplication matrix is
compared with the embedding value times the Vandermonde entry. The
error is the original polynomial residual times its finite correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMonicVandermondeResidual

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input matrix)
open GaussianPolynomialMultiplicationMatrix (stage)
open GaussianPolynomialMultiplicationResidualBound (leadingRows approximate_stage_evaluation)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (W W_lookup value_sum_pairing weight_upper)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator)
open GaussianScalarDeterminant (evaluatedTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

/-- The weighted matrix entry is the original multiplication-stage
evaluation at that same actual row argument. -/
theorem weighted_stage_at (F G m a c x L r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct (W L m) (evaluatedTable (matrix F G m a c) m x) m) r j ≐
      evaluate (values (stage F G m a c j) m x) (entry L r) := by
  let M := matrix F G m a c
  have inList := lt_congr (.eqRefl _) hs.eqSymm hr
  exact (product_lookup (W L m) (evaluatedTable M m x) m r j hr hj).eqTrans
    ((GaussianScalarPolynomialMatrixProduct.value_sum_as_dot (W L m) M m r j x hj).eqSymm.eqTrans
      ((value_sum_pairing L M m r j x hr inList).eqTrans
        (GaussianPolynomialMultiplicationMatrix.pairing_stage_evaluation F G m a c j x (entry L r) hm hj)))

/-- The actual approximate embedding row gives a paid error for the
actual Vandermonde product at the same selected root and column. -/
theorem weighted_stage_residual (F G m a c x L r j R A B : PTm n)
    (h : Γ ⊢[PRAAx] input F G m a c) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m)
    (hy : Γ ⊢[PRAAx] bounded (entry L r) R one) (hB : Γ ⊢[PRAAx] le one B)
    (hRoot : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) (entry L r)) A B) :
    let C := leadingRows (stageData F G m a c) x m
    Γ ⊢[PRAAx] distanceBounded
      (qmul (evaluate (values G m x) (entry L r)) (cell (W L m) r j))
      (cell (matrixProduct (W L m) (evaluatedTable (matrix F G m a c) m x) m) r j)
      (A*size C R j) (B*denominator C) := by
  intro C
  let y := entry L r
  have inList := lt_congr (.eqRefl _) hs.eqSymm hr
  have weight := (W_lookup L m r j hr hj).eqTrans (weight_upper L r j inList)
  have value := weighted_stage_at F G m a c x L r j h.andE₁ hs hr hj
  have error := approximate_stage_evaluation F G m a c x y j m R A B
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ (le_of_lt hj) hy hB hRoot
  exact distance_congr (qmul_congr (.eqRefl _) weight.eqSymm) value.eqSymm (.eqRefl _) (.eqRefl _) error

end LeanProofs.IPRA.Analysis.GaussianMonicVandermondeResidual
