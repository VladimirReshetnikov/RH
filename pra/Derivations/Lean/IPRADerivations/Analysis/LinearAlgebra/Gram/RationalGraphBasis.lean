import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect

/-! # The hyperbolic pairing of constraints and dual rows

The negative hyperbolic form interchanges the two blocks and
negates both. Its Gram matrix is the negative defect. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg subst_matNeg matMul_zero_left
  matMul_vcat_left matMul_hcat_vcat matEq_vcatMat transpose_vcatMat matAdd_congr_matEq
  matNeg_congr_matEq matAdd_zero_right matAdd_zero_left)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hyper (r : PTm n) :=
  vcatMat (hcatMat (zeroMat r r) (matNeg (identityMat r) r r) r r r)
    (hcatMat (matNeg (identityMat r) r r) (zeroMat r r) r r r) r r (r+r)

ipra_subst hyper [subst_vcatMat,subst_hcatMat,subst_zeroMat,subst_matNeg,subst_identityMat]

theorem hyper_mul (X Y r d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hyper r) (vcatMat X Y r r d) (r+r) (r+r) d)
      (vcatMat (matNeg Y r d) (matNeg X r d) r r d) (r+r) d := by
  have neg (A : PTm n) := matEq_trans (matMul_neg_left (Γ := Γ) (identityMat r) A r r d)
    (matNeg_congr_matEq (matMul_id_left A r d))
  refine matEq_trans (matMul_vcat_left _ _ _ r r (r+r) d) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_vcat _ _ X Y r r r d)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_left r r d X) (neg Y)) (matAdd_zero_left _ r d))
  exact matEq_trans (matMul_hcat_vcat _ _ X Y r r r d)
    (matEq_trans (matAdd_congr_matEq (neg X) (matMul_zero_left r r d Y)) (matAdd_zero_right _ r d))

theorem hyper_pairing (x y : Coordinates n) (d r : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (hyper r) (vcatMat x.constraint x.dual r r d)
      (vcatMat y.constraint y.dual r r d) (r+r) d) (matNeg (x.defect y d r) d d) d d := by
  refine matEq_trans (matMul_assoc _ (hyper r) _ d (r+r) (r+r) d) ?_
  refine matEq_trans (matMul_congr_left _ d (r+r) d (transpose_vcatMat x.constraint x.dual r r d)) ?_
  refine matEq_trans (matMul_congr_right _ d (r+r) d (hyper_mul y.constraint y.dual r d)) ?_
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ d r r d) (matEq_trans
    (matAdd_congr_matEq (matMul_neg_right _ y.dual d r d) (matMul_neg_right _ y.constraint d r d))
    (matEq_symm (neg_add _ _ d d)))

theorem hyper_gram (x : Coordinates n) (d r : PTm n) :
    let Z := vcatMat x.constraint x.dual r r d
    Γ ⊢[PRAAx] matEq (metricGram (hyper r) Z (r+r) d) (matNeg (x.defect x d r) d d) d d :=
  x.hyper_pairing x d r

#print axioms hyper_mul
#print axioms hyper_pairing
#print axioms hyper_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
