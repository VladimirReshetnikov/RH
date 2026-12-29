import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKeptTrace

/-! # Reading a normalized sum of traces on one fibre

Select the action matrices by their labels, add them and apply the
normalization once. The trace pairing with this operator recovers
the weighted sum of the individual trace tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalBlockTriangular (matMul_zero_right)
open RationalDivision (multiply_zero_left multiply_zero_right multiply_one_left)
open RationalFiniteSum (sum)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra (isEq isEq_of_eq isEq_of_ne)
open RationalMatrixFamilies (kept arguments subst_arguments kept_hit kept_miss)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_scale matTrace_zero)
open RationalNormalForm (normalize_fixed_point)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A W t : PTm 2} {N z j c F m y w : PTm n}

def fiberOperator (t A : PTm 2) (N z j c m y : PTm n) :=
  scaleMat c (matSum (kept t A) N (arguments j m z y) m) m m

ipra_subst fiberOperator [subst_scaleMat,subst_matSum,subst_arguments]

theorem fiberOperator.term (t A : PTm 2) (i z j c F m y : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (isEq (inst2 t i z) j)) (multiply c (test F (inst2 A i y) m)) ≐
      multiply c (test F (inst2 (kept t A) i (arguments j m z y)) m) := by
  ipra_cases (eq_or_ne (inst2 t i z) j) as [yes,no]
  · ipra_rw [kept_hit A m y yes] using [subst_multiply,subst_test]
    exact ipra_chain [multiply_congr (natCode_congr (isEq_of_eq yes)) (.eqRefl _),
      multiply_one_left _,normalize_fixed_point _ (multiply_guard _ _)]
  ipra_rw [kept_miss A m y no] using [subst_multiply,subst_test]
  have zero := (matTrace_congr_matEq (Γ := Γ) (matMul_zero_right m m m F)).eqTrans (matTrace_zero m)
  exact ipra_chain [multiply_congr (natCode_congr (isEq_of_ne no)) (.eqRefl _),
    multiply_zero_left _,← multiply_zero_right c,← multiply_congr (.eqRefl c) zero.wk]

theorem fiberOperator.trace (t A : PTm 2) (N z j c F m y : PTm n) :
    Γ ⊢[PRAAx] test F (fiberOperator t A N z j c m y) m ≐
      multiply c (sum (testBody (kept t A)) N (testData F m (arguments j m z y))) :=
  ipra_chain [matTrace_congr_matEq (scaleMat_mul_left c F _ m m m),matTrace_scale c _ m,
    multiply_congr (.eqRefl c) (test_sum_eq _ F m _ N)]

theorem fiberOperator.sum_eq
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 W (var 0) (Syn.shift w) ≐
        multiply (natCode (isEq (inst2 t (var 0) (Syn.shift z)) (Syn.shift j)))
          (multiply (Syn.shift c) (test (Syn.shift F) (inst2 A (var 0) (Syn.shift y)) (Syn.shift m))))) :
    Γ ⊢[PRAAx] sum W N w ≐ test F (fiberOperator t A N z j c m y) m := by
  refine Prf.eqTrans ?_ (fiberOperator.trace _ _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans (RationalKernel.sum_eq _ _ _ _ _ ?_)
    (sum_homogeneous (testBody (kept t A)) N c (testData F m (arguments j m z y)))
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_testData,subst_arguments]
  ipra_scope i _ _ shifting [z,j,c,F,m,y]
  exact ipra_chain [rows.allOpen.wk.impE hi,fiberOperator.term t A i z' j' c' F' m' y',
    ← multiply_congr (.eqRefl c') (test_body_at (kept t A) F' m' (arguments j' m' z' y') i),
    ← scaled_term _ _ _ _]

#print axioms fiberOperator.term
#print axioms fiberOperator.trace
#print axioms fiberOperator.sum_eq

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
