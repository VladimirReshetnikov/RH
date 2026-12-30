import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelTest

/-! # A test column with zero sums on translated radicals

The choice of test depends on a signed column H. One vector works
for every proper block size and every translating group element. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (kernelTest_zero rows_kill)
open RationalMatrixAlgebra (matEq matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d b g : PTm n}

def radicalTest (q d H : PTm n) :=
  let M := Tuple.total q d one
  RationalInnerInverse.kernelTest (radicalGram q d) H M M one

ipra_subst radicalTest [RationalInnerInverse.subst_kernelTest,subst_radicalGram,Tuple.subst_total]

theorem radicalTest.zero (q d H : PTm n) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] matEq (matMul (radicalGram q d) (radicalTest q d H) M M one) (zeroMat M one) M one :=
  kernelTest_zero (radicalGram q d) H (Tuple.total q d one) (Tuple.total q d one) one

theorem radicalTest.translate (H : PTm n)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q d one)) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] matEq (matMul (radicalTranslate q d b g) (radicalTest q d H) M M one)
      (zeroMat M one) M one :=
  rows_kill (radicalTranslate_rows hl hb hg) (radicalTest.zero q d H)

#print axioms radicalTest.zero
#print axioms radicalTest.translate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
