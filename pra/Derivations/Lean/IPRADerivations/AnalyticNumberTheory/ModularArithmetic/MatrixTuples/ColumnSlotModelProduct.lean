import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotModel

/-! # One marked comparison from tests on two summands

The weights are computed from the full product traces. Their
comparison needs only the restrictions to the selected coordinates,
so no transition data is required on the complementary spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 31500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInvariantSubspace (extension subst_extension)
open RationalMatrixAverages (compare_on_summands)
open RationalMetricTraceInequalities (powerTest subst_powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c D E F : PTm 2}
  {q p d f a b B L m G A T B' L' h H A' S K x y z w u v j r t W : PTm n}

def modelProduct (q p d f a B L m G A T k i o : PTm n) :=
  let n := a*Simultaneous.total q p d f
  testProduct q p d f a (extension B L (powerTest G A m k) n m)
    (extension B L T n m) i o

ipra_subst modelProduct [subst_testProduct,subst_extension,subst_powerTest,Simultaneous.subst_total]

theorem slotComparison_of_models (k i o : PTm n)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] slotModel U c D E F q p d f a B L m G A T K x z w u v)
    (l' : Γ ⊢[PRAAx] slotModel V c D E F q p d f b B' L' h H A' S K y z w u v)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (test : Γ ⊢[PRAAx] testsAt U V q p d f a b B L m B' L' h K x y j r t) :
    Γ ⊢[PRAAx] slotComparison q p d f a b
      (modelProduct q p d f a B L m G A T k i o) (modelProduct q p d f b B' L' h H A' S k i o) j r t := by
  let X := modelProduct q p d f a B L m G A T k i o
  let Y := modelProduct q p d f b B' L' h H A' S k i o
  let Z := slotTraceGap q p d f a b X Y j r t
  let R := radicalTest q d Z
  exact compare_on_summands k i o l.andE₁ l'.andE₁
    (slotModel.commutes R hf.andE₁ hp hj hr ht l)
    (slotModel.commutes R hf.andE₁ hp hj hr ht l')
    (testsAt.apply test (radicalTest.cancels Z hf))

#print axioms slotComparison_of_models

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
