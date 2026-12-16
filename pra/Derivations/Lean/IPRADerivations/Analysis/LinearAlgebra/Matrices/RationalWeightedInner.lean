import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerBound

/-! # Testing a finite linear combination of operators in the Hilbert–Schmidt pairing -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matMul_zero_right)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_right hsInner_scale_right hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr_matEq matTrace_mul_cyclic)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data subst_weighted)
open RationalFiniteSum (sum subst_sum sum_succ sum_ext termwiseEq subst_term)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

def testData (G H A s w x : PTm n) :=
  pairT (pairT G H) (pairT (pairT A s) (pairT w x))

ipra_subst testData

def testBody (c X : PTm 2) : PTm 2 :=
  let gh := fstT (var 1)
  let u := fstT (sndT (var 1))
  let v := sndT (sndT (var 1))
  multiply (inst2 c (var 0) (fstT v))
    (hsInner (fstT gh) (sndT gh) (fstT u) (inst2 X (var 0) (sndT v)) (sndT u) (sndT u))

theorem test_at (c X : PTm 2) (G H A s w x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody c X) i (testData G H A s w x) ≐
      multiply (inst2 c i w) (hsInner G H A (inst2 X i x) s s) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,testData G H A s w x] (testBody c X) ≐ _
  simp only [testBody,subst_multiply,subst_hsInner,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [testData,subst_multiply,subst_hsInner,subst_inst2]

theorem weighted_inner (c X : PTm 2) (G H A s N w x : PTm n) :
    Γ ⊢[PRAAx] hsInner G H A (weighted c X N w x s) s s ≐
      sum (testBody c X) N (testData G H A s w x) := by
  unfold weighted
  ipra_induct N using [subst_hsInner,subst_matSum,subst_sum,subst_data,subst_testData]
  · refine (hsInner_congr_matEq (matEq_refl _ _ _) (matSum_zero _ _ _)).eqTrans ?_
    exact (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans
      ((matTrace_zero _).eqTrans (sum_zero_eq_scalarZero _ _).eqSymm)
  · ipra_step [ih] using [subst_hsInner,subst_matSum,subst_sum,subst_data,subst_testData]
    refine (hsInner_congr_matEq (matEq_refl _ _ _) (matSum_succ _ _ _ _)).eqTrans ?_
    refine (hsInner_add_right _ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm
    refine add_congr ih ?_
    refine Prf.eqTrans ?_ (test_at _ _ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (hsInner_scale_right _ _ _ _ _ _ _)
    ipra_rw [weighted_at _ _ _ _ _ _] using [subst_hsInner]

#print axioms weighted_inner

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
