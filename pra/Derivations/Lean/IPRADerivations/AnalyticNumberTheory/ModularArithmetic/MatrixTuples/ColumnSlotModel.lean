import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotWeightTests

/-! # Transition data on one selected space

Only the second factor needs to commute with the marked action.
The same commutation law works for arbitrary test weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1410000
set_option maxRecDepth 25200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalFiberSum (columnWeight)
open RationalInvariantSubspace (extension subst_extension)
open RationalMatrixAverages (testModel subst_testModel)
open RationalProjectedEnergy (preserves subst_preserves commute_weighted)
open RationalProjectedEnergy.Regular (Span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c D E F : PTm 2}
  {q p d f a b B L m G A T B' L' h H A' S K x y z w u v j r t W : PTm n}

def slotModel (U c D E F : PTm 2) (q p d f a B L m G A T K x z w u v : PTm n) :=
  let N := Simultaneous.total q p d f
  testModel U c D E F K x z w u v B L (a*N) m G A T ⋏
  preserves Span.columnActions (extension B L T (a*N) m) N (a*N)
    (RationalProjectedEnergy.Regular.data a N (Simultaneous.args q p d f))

ipra_subst slotModel [subst_testModel,subst_preserves,subst_extension,
  RationalProjectedEnergy.Regular.subst_data,Simultaneous.subst_total,Simultaneous.subst_args]

theorem slotModel.commutes (W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (l : Γ ⊢[PRAAx] slotModel U c D E F q p d f a B L m G A T K x z w u v) :
    let n := a*Simultaneous.total q p d f
    Γ ⊢[PRAAx] RationalCyclicAction.commutes (extension B L T n m)
      (markedWeights q p d f a j r t W) n :=
  commute_weighted columnWeight W (slotActions_preserves hq hp hj hr ht l.andE₂)

#print axioms slotModel.commutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
