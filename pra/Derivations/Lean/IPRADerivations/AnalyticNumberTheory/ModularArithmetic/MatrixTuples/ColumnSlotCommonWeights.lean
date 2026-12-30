import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotKernelTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalWeightCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonTraceWeights

/-! # A comparison on shared generators suffices for the marked slot

The common expansion is a hypothesis on the two actual products.
Its coefficients may depend on the products. The comparison on the
generators need only hold against tests with zero radical sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1840000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalFiberSum (columnWeight)
open RationalMatrixAlgebra (matEq)
open RationalMatrixAverages (weighted subst_weighted characters subst_characters compare_common_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G c : PTm 2}
  {q p d f l s X Y j r t K x y z W : PTm n}

def comparesGenerators (F G : PTm 2) (q p d f l s j r t K x y : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let action := fun a => weighted columnWeight slotActions M (var 0)
    (slotArgs (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift j)
      (Syn.shift r) (Syn.shift t) a zero) (a*N)
  Fm.all (cancelsRadicals (Syn.shift q) (Syn.shift d) (var 0) ⟶
    characters F G (Syn.shift K) (action (Syn.shift l)) (action (Syn.shift s))
      (Syn.shift l*N) (Syn.shift s*N) (Syn.shift x) (Syn.shift y))

ipra_subst comparesGenerators [Syn.shift_subst,Syn.subst_shift,subst_cancelsRadicals,subst_characters,
  subst_weighted,subst_slotArgs,Tuple.subst_total,Simultaneous.subst_total]

theorem comparesGenerators_at
    (h : Γ ⊢[PRAAx] comparesGenerators F G q p d f l s j r t K x y)
    (z : Γ ⊢[PRAAx] cancelsRadicals q d W) :
    let M := Tuple.total q d one
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] characters F G K
      (weighted columnWeight slotActions M W (slotArgs q p d f j r t l zero) (l*N))
      (weighted columnWeight slotActions M W (slotArgs q p d f j r t s zero) (s*N))
      (l*N) (s*N) x y := by
  dsimp only
  ipra_elim h at W with [z] using [comparesGenerators,subst_cancelsRadicals,subst_characters,
    subst_weighted,subst_slotArgs,Tuple.subst_total,Simultaneous.subst_total]

theorem slotComparison_of_commonWeights (hf : Γ ⊢[PRAAx] field q d)
    (left : let n := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq X (weighted c F K z x n) n n)
    (right : let n := s*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq Y (weighted c G K z y n) n n)
    (h : Γ ⊢[PRAAx] comparesGenerators F G q p d f l s j r t K x y) :
    Γ ⊢[PRAAx] slotComparison q p d f l s X Y j r t := by
  have cancel := radicalTest.cancels (slotTraceGap q p d f l s X Y j r t) hf
  exact compare_common_weights left right (comparesGenerators_at h cancel)

#print axioms comparesGenerators_at
#print axioms slotComparison_of_commonWeights

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
