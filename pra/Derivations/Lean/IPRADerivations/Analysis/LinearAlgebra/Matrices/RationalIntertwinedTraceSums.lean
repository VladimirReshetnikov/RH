import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # Transport of finite trace sums through rectangular intertwining maps

Two opposite products of the maps give the sums of the local actions.
Only one map needs to intertwine the test operators. The two dimensions
and the two lengths may differ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matSum)
open RationalFiniteSum (sum)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F G A B X Y m r N M x y c w z : PTm n} {U V W Z : PTm 2}

theorem test_products_intertwine (B : PTm n)
    (link : Γ ⊢[PRAAx] matEq (matMul F A m m r) (matMul A G m r r) m r) :
    Γ ⊢[PRAAx] test F (matMul A B m r m) m ≐ test G (matMul B A r m r) r := by
  have h : Γ ⊢[PRAAx] matEq (matMul F (matMul A B m r m) m m m)
      (matMul A (matMul G B r r m) m r m) m m := by ipra_mat_mul [link]
  exact ipra_chain [matTrace_congr_matEq h, matTrace_mul_cyclic A (matMul G B r r m) m r,
    matTrace_congr_matEq (matMul_assoc G B A r r m r)]

theorem test_sums_intertwine
    (link : Γ ⊢[PRAAx] matEq (matMul F A m m r) (matMul A G m r r) m r)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m r m) (matSum U N x m) m m)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r m r) (matSum V M y r) r r) :
    Γ ⊢[PRAAx] sum (testBody U) N (testData F m x) ≐ sum (testBody V) M (testData G r y) :=
  ipra_chain [← test_sum_eq U F m x N,
    ← matTrace_congr_matEq (matMul_congr_right F m m m ab),
    test_products_intertwine B link,
    matTrace_congr_matEq (matMul_congr_right G r r r ba), test_sum_eq V G r y M]

/-- The given weights read the traces of the actions `X Uᵢ` against the
ambient test `F`, with a common rational normalization `c`. -/
def actionTraceWeights (U W : PTm 2) (c F X m N x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 W (var 0) (Syn.shift w) ≐ multiply (Syn.shift c)
      (test (Syn.shift F) (matMul (Syn.shift X) (inst2 U (var 0) (Syn.shift x))
        (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m)))

ipra_subst actionTraceWeights [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_multiply,
  subst_test,subst_matMul]

theorem actionTraceWeights.sum_eq (h : Γ ⊢[PRAAx] actionTraceWeights U W c F X m N x w) :
    Γ ⊢[PRAAx] sum W N w ≐ multiply c (sum (testBody U) N (testData (matMul F X m m m) m x)) := by
  refine Prf.eqTrans (RationalKernel.sum_eq _ _ _ _ _ ?_)
    (sum_homogeneous (testBody U) N c (testData (matMul F X m m m) m x))
  unfold actionTraceWeights at h
  ipra_enter [hi] using [subst_pairT,subst_testData,subst_matMul]
  ipra_scope i _ _ shifting [F,X,m,x]
  exact ipra_chain [h.allOpen.wk.impE hi,
    ← multiply_congr (.eqRefl _) (matTrace_congr_matEq
      (matMul_assoc F' X' (inst2 U i x') m' m' m' m')),
    ← multiply_congr (.eqRefl _) (test_body_at U (matMul F' X' m' m' m') m' x' i),
    ← scaled_term _ _ _ _]

theorem actionTraceWeights.sum_intertwine
    (left : Γ ⊢[PRAAx] actionTraceWeights U W c F X m N x w)
    (right : Γ ⊢[PRAAx] actionTraceWeights V Z c G Y r M y z)
    (ambient : Γ ⊢[PRAAx] matEq (matMul F A m m r) (matMul A G m r r) m r)
    (act : Γ ⊢[PRAAx] matEq (matMul X A m m r) (matMul A Y m r r) m r)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m r m) (matSum U N x m) m m)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r m r) (matSum V M y r) r r) :
    Γ ⊢[PRAAx] sum W N w ≐ sum Z M z := by
  have link : Γ ⊢[PRAAx] matEq (matMul (matMul F X m m m) A m m r)
      (matMul A (matMul G Y r r r) m r r) m r := by ipra_mat_mul [act, ambient]
  exact ipra_chain [actionTraceWeights.sum_eq left,
    multiply_congr (.eqRefl c) (test_sums_intertwine link ab ba),
    ← actionTraceWeights.sum_eq right]

#print axioms test_sums_intertwine
#print axioms actionTraceWeights.sum_intertwine

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
