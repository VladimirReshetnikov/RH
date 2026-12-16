import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Test a matrix average by a single rational finite sum -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_add
  matTrace_scale matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum subst_matAvg)
open RationalBlockTriangular (matMul_zero_right)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat_mul_left)
open RationalOrthogonalBasis (positive_nonneg)
open private scalarZero_eq_integerCode_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPermutationSum (permutes reindexes sum_eq)
open RationalFiniteSum (subst_sum)
open RationalAlgebra (add_congr multiply_congr)
open RationalMatrixTraceAndProjectors (matTrace_zero)

def testBody (F : PTm 2) : PTm 2 :=
  test (fstT (var 1)) (inst2 F (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

def testData (D m x : PTm n) := pairT D (pairT m x)

ipra_subst testData

theorem test_body_at (F : PTm 2) (D m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody F) i (testData D m x) ≐ test D (inst2 F i x) m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,testData D m x] (testBody F) ≐ _
  simp only [testBody,subst_test,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := snd_pair (Γ := Γ) D (pairT m x)
  ipra_rw [fst_pair D (pairT m x),e.fstE,e.sndE] using [subst_test,subst_inst2]

theorem test_sum_eq (F : PTm 2) (D m x N : PTm n) :
    Γ ⊢[PRAAx] test D (matSum F N x m) m ≐ RationalFiniteSum.sum (testBody F) N (testData D m x) := by
  ipra_induct N using [subst_test,subst_matSum,subst_sum,subst_testData]
  · refine (matTrace_congr_matEq (matEq_trans (matMul_congr_right D m m m (matSum_zero F x m))
      (matMul_zero_right m m m D))).eqTrans ?_
    exact ((matTrace_zero m).eqTrans scalarZero_eq_integerCode_zero).eqTrans
      (RationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih] using [subst_test,subst_matSum,subst_sum,subst_testData]
    exact (test_succ F _ _ _ _).eqTrans ((add_congr ih (test_body_at F _ _ _ _).eqSymm).eqTrans
      (RationalFiniteSum.sum_succ _ _ _).eqSymm)

theorem test_avg_eq (F : PTm 2) (D m x N : PTm n) :
    Γ ⊢[PRAAx] test D (matAvg F N x m) m ≐ multiply (reciprocal (natCode N))
      (RationalFiniteSum.sum (testBody F) N (testData D m x)) :=
  (test_avg F D N x m).eqTrans (multiply_congr (.eqRefl _) (test_sum_eq F D m x N))

theorem test_reindex {F B p q : PTm 2} {D E m N x y z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      test (Syn.shift D) (inst2 F (inst2 p (var 0) (Syn.shift z)) (Syn.shift x)) (Syn.shift m) ≐
      test (Syn.shift E) (inst2 B (var 0) (Syn.shift y)) (Syn.shift m))) :
    Γ ⊢[PRAAx] test D (matAvg F N x m) m ≐ test E (matAvg B N y m) m := by
  have eq : Γ ⊢[PRAAx] reindexes (testBody F) (testBody B) p N (testData D m x) (testData E m y) z := by
    unfold reindexes
    ipra_enter [hi] using [subst_testData,subst_inst2]
    exact (test_body_at F _ _ _ _).eqTrans
      ((h.allOpen.wk.impE hi).eqTrans (test_body_at B _ _ _ _).eqSymm)
  exact (test_avg_eq F D m x N).eqTrans ((multiply_congr (.eqRefl _) (sum_eq perm eq)).eqTrans
    (test_avg_eq B E m y N).eqSymm)

#print axioms test_reindex

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
