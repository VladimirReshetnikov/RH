import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # Discriminant of a product of integral trace orders -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open GaussianRationalSyntheticBounds (natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockRank (absolute_power)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalKroneckerProduct (determinant_matKron)
open RationalMatrixAlgebra (determinant_congr_matEq)
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n}

def disc (A : TraceOrder n) := magnitude (determinant (basisTraceGram A.E A.C A.dim) A.dim)

theorem disc_positive (ha : Γ ⊢[PRAAx] A.valid) : Γ ⊢[PRAAx] le one A.disc := by
  have metric := bounded_order_metric ha
  exact symmetric_positive_nonzero _ _ metric.andE₁ metric.andE₂.andE₁

theorem tensor_disc (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid) :
    Γ ⊢[PRAAx] (A.tensor B).disc ≐ pw A.disc B.dim * pw B.disc A.dim := by
  have left := abs_integer _ (determinant_denominator_one _ _ (bounded_order_metric ha).andE₂.andE₂)
  have right := abs_integer _ (determinant_denominator_one _ _ (bounded_order_metric hb).andE₂.andE₂)
  have both := abs_integer _ (determinant_denominator_one _ _
    (bounded_order_metric (tensor_valid ha hb)).andE₂.andE₂)
  have gram := determinant_congr_matEq _ _ _ (tensor_gram (Γ := Γ) A.E B.E A.C B.C A.dim B.dim)
  apply natCode_inj
  refine rationalEq_trans (rationalEq_symm both) (rationalEq_trans (abs_congr gram) ?_)
  refine rationalEq_trans (abs_congr (determinant_matKron _ _ _ _)) (rationalEq_trans (abs_mul _ _) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (absolute_power B.dim left)
    (absolute_power A.dim right)) (rationalEq_of_eq (natCode_multiply _ _))

theorem tensor_disc_square {u v : PTm n}
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ea : Γ ⊢[PRAAx] A.dim ≐ two*u) (eb : Γ ⊢[PRAAx] B.dim ≐ two*v) :
    Γ ⊢[PRAAx] (A.tensor B).disc ≐ pw (pw A.disc v * pw B.disc u) two := by
  refine (tensor_disc ha hb).eqTrans ?_
  ipra_rw [ea,eb]
  ipra_pow_eq

#print axioms disc_positive
#print axioms tensor_disc
#print axioms tensor_disc_square

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
