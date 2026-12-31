import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixPartsAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Squared operator bounds under Gaussian changes of coordinates

Realification sends conjugate transpose to transpose and hence sends
the unit-weight Gram matrix to the Euclidean Gram matrix. Right
multiplication by an isometry preserves an upper bound. For a square
isometry an upper bound in the rotated coordinates also suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matId)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint gram)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalGramPullback (metricGram_congr_matEq metricGram_pullback
  metricGram_right_factor metricGram_right_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq matKron_neg_right matKron_neg_left)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_metricGram loewnerLe_refl)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (transpose_matAdd)
open RationalMatrixScaling (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixTranspose (transpose_identityMat)
open RationalRealification (transpose_J realify_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A U m k s q : PTm n}

theorem transpose_realified (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (realified A m k) (m*two) (k*two))
      (realified (adjoint A m k) k m) (k*two) (m*two) := by
  refine matEq_trans ?_ (matEq_symm (realified_of_parts (parts_adjoint (coordinates A m k))))
  refine matEq_trans (transpose_matAdd _ _ _ _) (matAdd_congr_matEq ?_ ?_)
  · exact matEq_trans (transpose_matKron _ _ _ _ _ _)
      (matKron_congr_matEq (matEq_refl _ _ _) (transpose_identityMat _))
  · exact ipra_chain matEq_trans with matEq_symm [
      transpose_matKron _ _ _ _ _ _,matKron_congr_matEq (matEq_refl _ _ _) transpose_J,
      matKron_neg_right _ _ _ _ _ _,← matKron_neg_left _ _ _ _ _ _]

theorem metricGram_realified (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (m*two)) (realified A m k) (m*two) (k*two))
      (realified (gram A m k) k k) (k*two) (k*two) :=
  matEq_trans (matMul_congr_left _ _ _ _
    (matEq_trans (matMul_id_right _ _ _) (transpose_realified A m k))) (realified_product _ _ _ _ _)

theorem metricGram_of_unit_gram (h : Γ ⊢[PRAAx] gram U m k ≐ matId k) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (m*two)) (realified U m k) (m*two) (k*two))
      (identityMat (k*two)) (k*two) (k*two) := by
  refine matEq_trans (metricGram_realified U m k) ?_
  ipra_rw [h] using [subst_matEq,subst_realified]
  exact matEq_trans (realified_of_parts (parts_id _)) (realify_id _)

theorem squaredGain_of_unit_gram (h : Γ ⊢[PRAAx] gram U m k ≐ matId k) :
    Γ ⊢[PRAAx] squaredGain U m k scalarOne :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_of_unit_gram h))
    (matEq_symm (scaleMat_one _ _ _)) (loewnerLe_refl _ _)

theorem squaredGain_left_isometry (u : Γ ⊢[PRAAx] gram U m k ≐ matId k)
    (h : Γ ⊢[PRAAx] squaredGain A k s q) :
    Γ ⊢[PRAAx] squaredGain (rightMap U A m k s) m s q :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_pullback
    (matEq_symm (realified_product U A m k s)) (metricGram_of_unit_gram u))) (matEq_refl _ _ _) h

private theorem gain_pullback {B V : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul (realified A m k) V (m*two) (k*two) (s*two))
      (realified B m s) (m*two) (s*two))
    (iso : Γ ⊢[PRAAx] matEq (metricGram (identityMat (k*two)) V (k*two) (s*two))
      (identityMat (s*two)) (s*two) (s*two))
    (h : Γ ⊢[PRAAx] squaredGain A m k q) :
    Γ ⊢[PRAAx] squaredGain B m s q :=
  loewnerLe_congr_matEq
    (matEq_trans (matEq_symm (metricGram_right_factor _ _ _ _ _ _))
      (metricGram_congr_matEq (matEq_refl _ _ _) eq))
    (matEq_trans (metricGram_scale_metric _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) iso))
    (loewnerLe_metricGram _ _ _ _ _ h)

theorem squaredGain_right_isometry (u : Γ ⊢[PRAAx] gram U k s ≐ matId s)
    (h : Γ ⊢[PRAAx] squaredGain A m k q) :
    Γ ⊢[PRAAx] squaredGain (rightMap A U m k s) m s q :=
  gain_pullback (realified_product _ _ _ _ _) (metricGram_of_unit_gram u) h

/-- Undo a square rotation without requiring a separate right-inverse witness. -/
theorem squaredGain_of_right_unitary (u : Γ ⊢[PRAAx] gram U k k ≐ matId k)
    (h : Γ ⊢[PRAAx] squaredGain (rightMap A U m k k) m k q) :
    Γ ⊢[PRAAx] squaredGain A m k q := by
  have iso := metricGram_of_unit_gram u
  have inv := right_of_equal_width (.eqRefl _) iso
  exact gain_pullback (matEq_trans
    (matMul_congr_left _ _ _ _ (matEq_symm (realified_product A U m k k)))
    (matMul_inverse_pair_right _ _ inv)) (metricGram_right_inverse inv iso) h

#print axioms transpose_realified
#print axioms metricGram_realified
#print axioms metricGram_of_unit_gram
#print axioms squaredGain_of_unit_gram
#print axioms squaredGain_left_isometry
#print axioms squaredGain_right_isometry
#print axioms squaredGain_of_right_unitary

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
