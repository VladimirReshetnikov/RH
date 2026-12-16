import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphBasis

/-! # Splitting an ambient form into four coordinate maps

Use the same chart for every frame. The negative part and
the hyperbolic part enter the block form with minus signs.
A presentation of the ambient metric by this form then gives
the pairing decomposition used in the graph construction. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (matNeg matAdd_congr_matEq)
open RationalBorderMetric (cross_vcat)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G p h d r : PTm n}

def model (J C p h r : PTm n) :=
  blockDiagMat (blockDiagMat J (matNeg C h h) p h) (hyper r) (p+h) (r+r)

def chart (x : Coordinates n) (p h d r : PTm n) :=
  vcatMat (vcatMat x.pos x.negPart p h d) (vcatMat x.constraint x.dual r r d) (p+h) (r+r) d

theorem negative_gram (C X h d : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (matNeg C h h) X h d) (matNeg (metricGram C X h d) d d) d d :=
  matEq_trans (matMul_congr_left X d h d (matMul_neg_right _ C d h h))
    (matMul_neg_left _ X d h d)

theorem model_gram (x : Coordinates n) (J C p h d r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d)
      (matSub (matSub (metricGram J x.pos p d) (metricGram C x.negPart h d) d d)
        (x.defect x d r) d d) d d := by
  let A := vcatMat x.pos x.negPart p h d
  let B := vcatMat x.constraint x.dual r r d
  have middle := matEq_trans (cross_vcat (Γ := Γ) J (matNeg C h h)
    x.pos x.negPart x.pos x.negPart p h d d)
    (matAdd_congr_matEq (matEq_refl _ d d) (negative_gram C x.negPart h d))
  exact matEq_trans (cross_vcat _ _ A B A B (p+h) (r+r) d d)
    (matAdd_congr_matEq middle (hyper_gram x d r))

theorem of_model (x : Coordinates n)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) :
    Γ ⊢[PRAAx] x.split x J C G p h d r := by
  have value := matEq_trans (matEq_symm (x.model_gram J C p h d r)) gram
  exact matEq_trans (matEq_symm (matAdd_sub_cancel _ (x.defect x d r) d d))
    (matAdd_congr_matEq value (matEq_refl _ d d))

#print axioms model_gram
#print axioms of_model

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
