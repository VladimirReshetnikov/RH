import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBoundedAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight

/-! # Multiplication bounds in a rectangular system of coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnHeight (height entries_height le_of_entries)
open RationalEmbeddedLength (entries_mul entries_congr)
open RationalIntegralBlocks (integerBasis integerRect integer_mul)
open RationalMatrixAlgebra (matMul matMul_assoc matEq_symm)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

variable {M : PRAModel} {x : M.V} {E e F d m C v w H : PTm 1}

def imageHeight {n : ℕ} (F m d v : PTm n) := height (matMul F v m d one) m

/-- The height estimate needed to pass from a short preimage to a unit. -/
def ImageProduct (M : PRAModel) (x : M.V) (E F d m C : PTm 1) : Prop :=
  ∀ {v w}, integerRect v d one ∈ theory M x → integerRect w d one ∈ theory M x →
    le (imageHeight F m d (algMul E d v w))
      (d * m * C * imageHeight F m d v * height w d) ∈ theory M x

/-- Only the first factor needs a bound in the transformed coordinates.
The second uses ordinary coefficient height. -/
theorem CoordinateAction.product (a : CoordinateAction M x E F d m C)
    (alg : isCommRatAlg E e d ∈ theory M x) (base : integerBasis E d ∈ theory M x)
    (iF : integerRect F m d ∈ theory M x)
    (iv : integerRect v d one ∈ theory M x) (iw : integerRect w d one ∈ theory M x) :
    le (imageHeight F m d (algMul E d v w))
      (d * m * C * imageHeight F m d v * height w d) ∈ theory M x := by
  have cap := a.columns alg (v := v) (H := imageHeight F m d v) (by
    ipra_derive []
    exact entries_height _ _)
  ipra_derive [base,iF,iv,iw,cap]
  have bound := entries_mul cap (entries_height w d)
  have h := le_of_entries (integer_mul iF (integer_product base iv iw))
    (entries_congr (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) bound)
  exact le_congr (.eqRefl _) (by ipra_ring) h

theorem CoordinateAction.image_product (a : CoordinateAction M x E F d m C)
    (alg : isCommRatAlg E e d ∈ theory M x) (base : integerBasis E d ∈ theory M x)
    (iF : integerRect F m d ∈ theory M x) : ImageProduct M x E F d m C :=
  fun iv iw => a.product alg base iF iv iw

#print axioms CoordinateAction.product
#print axioms CoordinateAction.image_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
