import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionBalance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedCommutation

/-! # A commuting test preserves the two identity sums

The argument applies to any tag and does not use multiplicativity
or the frame equations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixFamilies (commutes_sum_kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p a m h d y F : PTm n}

theorem commutingTest.preserves {q : PTm n}
    (comm : Γ ⊢[PRAAx] commutingTest A q m d y F) :
    Γ ⊢[PRAAx] RationalProjectedEnergy.preserves A F (size q m m) d y := by
  unfold RationalProjectedEnergy.preserves
  ipra_enter [hi] with [comm] using [subst_commutingTest,subst_size,RationalMatrixAlgebra.subst_matEq,
    RationalMatrixAlgebra.subst_matMul,subst_inst2]
  exact commutingTest.atIndex comm hi

theorem commutingTest.actionSum (t : PTm 2) (z c : PTm n)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y F) :
    Γ ⊢[PRAAx] RationalCyclicAction.commutes F (actionSum t A p a m h z c F d y) d := by
  let q := pw p (signatureDepth a m h)
  let v := keyArgs p a m h z zero zero zero (actionArgs c F d y)
  exact commutes_sum_kept t (inst2 t (unit q m) v) v (commutingTest.preserves comm)

#print axioms commutingTest.preserves
#print axioms commutingTest.actionSum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
