import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedRows

/-! # Pairing all columns of a frame in split coordinates

The positive and constraint rows vanish on the frame. The dual
and negative rows read the identity, so pairing the whole frame
recovers the constraint and the weighted negative rows together. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg matAdd matAdd_assoc matAdd_zero_left matAdd_congr_matEq
  transpose_vcatMat transpose_identityMat matMul_hcat_vcat)
open RationalBorderMetric (pairRows)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalMetricPairing (pairing)
open private vanish vanish_pairing from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintPair

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G F p h d r : PTm n}

def negativeRows (x : Coordinates n) (C h d r : PTm n) :=
  vcatMat x.constraint (matMul C x.negPart h h d) r h d

theorem tail_pairing (x : Coordinates n) (C : PTm n)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (read : Γ ⊢[PRAAx] matEq (matMul (x.tailRows h d r) F (r+h) d (r+h))
      (identityMat (r+h)) (r+h) (r+h)) :
    let A := matAdd (x.defect x d r) (pairing C x.negPart x.negPart h d) d d
    Γ ⊢[PRAAx] matEq (matMul (transpose F d (r+h)) A (r+h) d d)
      (x.negativeRows C h d r) (r+h) d := by
  intro A
  let T := transpose F d (r+h)
  let B := matMul (transpose x.dual r d) x.constraint d r d
  let D := matMul C x.negPart h h d
  let W := x.negativeRows C h d r
  let U := transpose (x.tailRows h d r) (r+h) d
  have unit := matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _))
    (matEq_trans (transpose_congr_matEq read) (transpose_identityMat _))
  have top := matEq_trans (matMul_add_right T _ B (r+h) d d)
    (matEq_trans (matAdd_congr_matEq (vanish x.dual fr.andE₂.andE₁)
      (matEq_refl _ _ _)) (matAdd_zero_left _ _ _))
  have split := matEq_trans (matMul_congr_left W d (r+h) d
    (transpose_vcatMat (Γ := Γ) x.dual x.negPart r h d)) (matMul_hcat_vcat _ _ _ _ d r h d)
  refine matEq_trans (matMul_add_right T _ _ (r+h) d d) (matEq_trans
    (matAdd_congr_matEq top (matMul_congr_right T _ _ _ (matMul_assoc _ C x.negPart d h h d))) ?_)
  refine matEq_trans (matEq_symm (matMul_add_right _ _ _ _ _ _)) ?_
  exact matEq_trans (matMul_congr_right T _ _ _ (matEq_symm split))
    (matEq_trans (matEq_symm (matMul_assoc T U W (r+h) d (r+h) d))
      (matEq_trans (matMul_congr_left W _ _ _ unit) (matMul_id_left W _ _)))

theorem chart_pair_rows (x : Coordinates n)
    (s : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (read : Γ ⊢[PRAAx] matEq (matMul (x.tailRows h d r) F (r+h) d (r+h))
      (identityMat (r+h)) (r+h) (r+h)) :
    Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d) (r+h) d := by
  let T := transpose F d (r+h)
  let Q := pairing C x.negPart x.negPart h d
  let A := matAdd (x.defect x d r) Q d d
  have sum := matEq_trans (matEq_symm (matAdd_assoc G (x.defect x d r) Q d d))
    (matEq_trans (matAdd_congr_matEq (matEq_symm s) (matEq_refl _ _ _))
      (matAdd_sub_cancel _ _ _ _))
  apply matEq_eq_matNeg_of_matAdd_zero
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (x.tail_pairing C fr read))) ?_
  exact matEq_trans (matEq_symm (matMul_add_right T G A (r+h) d d))
    (matEq_trans (matMul_congr_right T _ _ _ sum) (vanish_pairing J fr.andE₁))

#print axioms tail_pairing
#print axioms chart_pair_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
