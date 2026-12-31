import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorExtension
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurProductAndOppenheim

/-! # Extending a Gaussian operator between rational coordinate frames

The rational coordinate reader acts separately on real and imaginary
parts. Its energy bound lifts by tensoring with the two-dimensional
identity. The extension is a Gaussian product and its action on the
input frame agrees with the specified product as a table code. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianOperatorExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
  (rightMap_canonical rightMap_id_right)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (right_map_code)
open GaussianMatrixEnergy (realified realified_matrix realified_product squaredGain)
open GaussianRationalRightMapRank (rightMap)
open GaussianRightMapCode (right_map_compose right_map_congr)
open RationalArgmin (rationalLE)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq metricGram_id_basis)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_id matKron_congr_matEq matKron_scale_left metricGram_matKron)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalOperatorExtension (reader reader_map compose_energy)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef_of_positivePivots symmetric_scaleMat)
open RationalPrimeValuation (nonzero)
open RationalRealification (doubleMetric)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)
open RationalSchurProductAndOppenheim (loewnerLe_matKron_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G T a b r k q : PTm n}

def extend (F G T b k a r : PTm n) : PTm n :=
  rightMap (rightMap (matrix G a r) T a r k)
    (matrix (reader (identityMat b) F b k) k b) a k b

ipra_subst extend

theorem extend_map (G T a r : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) F b k) k)) :
    Γ ⊢[PRAAx] rightMap (extend F G T b k a r) (matrix F b k) a b k ≐
      rightMap (matrix G a r) T a r k := by
  let R := reader (identityMat b) F b k
  let U := rightMap (matrix G a r) T a r k
  have inv := ((matrix_eq_iff _ _ _ _).iffMpr (reader_map hn)).eqTrans (matrix_identityMat k)
  exact ipra_chain [right_map_compose U (matrix R k b) (matrix F b k) a k b k,
    right_map_congr a k k (.eqRefl U) ((matrix_matMul R F k b k).eqSymm.eqTrans inv),
    right_map_code (rightMap_id_right U a k (rightMap_canonical _ _ _ _ _))]

theorem realified_gram (H V m s : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (doubleMetric H m)
      (realified (matrix V m s) m s) (m*two) (s*two))
      (doubleMetric (metricGram H V m s) s) (s*two) (s*two) :=
  matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (realified_matrix V m s))
    (matEq_trans (metricGram_matKron _ _ _ _ _ _ _ _)
      (matKron_congr_matEq (matEq_refl _ _ _) (metricGram_id_basis _ _)))

theorem realified_bound {H K A : PTm n}
    (sh : Γ ⊢[PRAAx] symmetric H a) (sk : Γ ⊢[PRAAx] symmetric K b)
    (h : Γ ⊢[PRAAx] loewnerLe (metricGram H A a b) K b) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (doubleMetric H a)
      (realified (matrix A a b) a b) (a*two) (b*two)) (doubleMetric K b) (b*two) :=
  loewnerLe_congr_matEq (matEq_symm (realified_gram _ _ _ _)) (matEq_refl _ _ _)
    (loewnerLe_matKron_left _ _ _ b two (metricGram_symmetric _ _ _ _ sh) sk (sym two)
      (posSemiDef_of_positivePivots _ _ (sym two) (pivots two)) h)

/-- A rational operator bound suffices for all Gaussian inputs. -/
theorem squaredGain_matrix {A : PTm n}
    (h : Γ ⊢[PRAAx] loewnerLe (metricGram (identityMat a) A a b)
      (scaleMat q (identityMat b) b b) b) :
    Γ ⊢[PRAAx] squaredGain (matrix A a b) a b q :=
  loewnerLe_congr_matEq (metricGram_congr_matEq (matKron_id a two) (matEq_refl _ _ _))
    (matEq_trans (matKron_scale_left _ _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id b two)))
    (realified_bound (sym a) (symmetric_scaleMat _ _ _ (sym b)) h)

theorem reader_energy
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) F b k) k)) :
    let R := reader (identityMat b) F b k
    Γ ⊢[PRAAx] loewnerLe (metricGram (doubleMetric (metricGram (identityMat b) F b k) k)
      (realified (matrix R k b) k b) (k*two) (b*two)) (identityMat (b*two)) (b*two) :=
  loewnerLe_congr_matEq (matEq_refl _ _ _) (matKron_id b two)
    (realified_bound (metricGram_symmetric _ F b k (sym b)) (sym b)
      (RationalOperatorExtension.reader_energy (sym b) (pivots b) hn))

theorem extend_energy
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) F b k) k))
    (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (ht : Γ ⊢[PRAAx] loewnerLe (metricGram (doubleMetric (metricGram (identityMat a) G a r) r)
      (realified T r k) (r*two) (k*two))
      (scaleMat q (doubleMetric (metricGram (identityMat b) F b k) k) (k*two) (k*two)) (k*two)) :
    Γ ⊢[PRAAx] squaredGain (extend F G T b k a r) a b q := by
  let R := reader (identityMat b) F b k
  have hG := matEq_trans (matEq_symm (realified_gram (Γ := Γ) (identityMat a) G a r))
    (metricGram_congr_matEq (matKron_id a two) (matEq_refl _ _ _))
  have bound := compose_energy hq (reader_energy hn) (loewnerLe_congr_matEq
    (metricGram_congr_matEq hG (matEq_refl _ _ _)) (matEq_refl _ _ _) ht)
  refine loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _) ?_)
    (matEq_refl _ _ _) bound
  exact matEq_trans (matMul_congr_left _ _ _ _ (realified_product (matrix G a r) T a r k))
    (realified_product _ (matrix R k b) a k b)

#print axioms subst_extend
#print axioms extend_map
#print axioms realified_gram
#print axioms realified_bound
#print axioms squaredGain_matrix
#print axioms reader_energy
#print axioms extend_energy

end LeanProofs.IPRA.Analysis.GaussianOperatorExtension
