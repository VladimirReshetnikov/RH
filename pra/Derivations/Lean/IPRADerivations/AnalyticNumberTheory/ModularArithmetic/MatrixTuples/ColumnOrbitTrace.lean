import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOrbitLinks

/-! # Exact slot traces from two products of an explicit orbit matrix

The free data are the starting vectors and a reverse map. The
orbit matrix satisfies all the action identities. It remains to
compare its two products with the given tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l X Z D : PTm n}

theorem orbitMatrix.exactTrace (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (src : let k := l*Simultaneous.total q p d f
      let H := orbitMatrix A q p d f j a h c U m y l Z
      Γ ⊢[PRAAx] matEq (testedIdentity A q d a h c U m y) (matMul H D m k m) m m)
    (tgt : let k := l*Simultaneous.total q p d f
      let H := orbitMatrix A q p d f j a h c U m y l Z
      Γ ⊢[PRAAx] matEq (matMul (matMul D H k m k) (fixedAction q p d f j r t l zero) k k k)
        (transpose X k k) k k) :
    Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X :=
  slotDuality.exactTrace hf act comm (slotDuality.of_axis hf.andE₁ hp hj hr ht src tgt
    (orbitMatrix.links c l Z hf hp hj act comm))

#print axioms orbitMatrix.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
