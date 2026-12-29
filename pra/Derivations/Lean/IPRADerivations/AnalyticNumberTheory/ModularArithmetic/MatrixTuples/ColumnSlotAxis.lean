import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotSeparation

/-! # One intertwiner for all complementary indices

Factor the tested identity sum. Its first map needs to intertwine
only the action with all other coordinates equal to the identity.
Read the transpose of the test after inserting those coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (identityOperator subst_identityOperator)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t l a h m y c U X H D : PTm n}

def testedIdentity (A : PTm 2) (q d a h c U m y : PTm n) :=
  matMul U (identityOperator A q d a h c m y) m m m

ipra_subst testedIdentity [subst_matMul,subst_identityOperator]

theorem slotDuality.of_axis (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (src : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (testedIdentity A q d a h c U m y) (matMul H D m k m) m m)
    (tgt : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (matMul (matMul D H k m k) (fixedAction q p d f j r t l zero) k k k)
        (transpose X k k) k k)
    (links : Γ ⊢[PRAAx] slotLinks A q p d f j zero zero a h m y l H H) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] slotDuality A q p d f j r t a h c U m y l X H D
      (matMul H (fixedAction q p d f j r t l zero) m k k) :=
  .andI src (.andI (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) tgt)
    (slotLinks.insert hq hp hj hr ht links))

#print axioms slotDuality.of_axis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
