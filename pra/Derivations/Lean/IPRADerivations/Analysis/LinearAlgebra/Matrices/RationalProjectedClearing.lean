import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! # Local clearing of a projected map in two frames

Factor the test as R = A H with A integral. In the H coordinates
the projection and the input map contribute separately to the cost.
When the input map is integral in those coordinates, only the
projection needs clearing.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalImageSection (cancel_inner)
open RationalLocalClearing (clearCost cost_integral_left cost_integral_right cost_product)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p R A H P Z F L m s : PTm n}

theorem projected_factor (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) :
    Γ ⊢[PRAAx] matEq (matMul R (localMap P Z F m s) L m s)
      (matMul A (matMul (localMap H P H m m) (localMap H Z F m s) m m s) L m s) L s := by
  let J := leftInverse F s s
  let Y := matMul Z J m s s
  refine matEq_trans (matMul_congr_left _ _ _ _ ra) (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
  refine matMul_congr_right A L m s ?_
  refine matEq_trans (matMul_congr_right H m m s (matMul_assoc P Z J m m s s)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc H P Y m m m s)) (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right _ m m s (matMul_assoc H Z J m m s s))
    (cancel_inner _ Y m s (left_inverse _ _ _ rank))

theorem projected_cost_product (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m) :
    Γ ⊢[PRAAx] le (clearCost p (matMul R (localMap P Z F m s) L m s) L s)
      (clearCost p (matMul (localMap H P H m m) (localMap H Z F m s) m m s) m s) :=
  le_congr (clearCost_congr_matEq _ _ _ _ _ hp (projected_factor rank ra)).eqSymm (.eqRefl _)
    (cost_integral_left _ _ _ _ _ _ hp ha)

theorem projected_cost (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m) :
    Γ ⊢[PRAAx] le (clearCost p (matMul R (localMap P Z F m s) L m s) L s)
      (clearCost p (localMap H P H m m) m m + clearCost p (localMap H Z F m s) m s) :=
  le_trans (projected_cost_product hp rank ra ha) (cost_product _ _ _ _ _ _ hp)

theorem projected_cost_of_integral (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m)
    (hz : Γ ⊢[PRAAx] integralRect p (localMap H Z F m s) m s) :
    Γ ⊢[PRAAx] le (clearCost p (matMul R (localMap P Z F m s) L m s) L s)
      (clearCost p (localMap H P H m m) m m) :=
  le_trans (projected_cost_product hp rank ra ha) (cost_integral_right _ _ _ _ _ _ hp hz)

#print axioms projected_cost
#print axioms projected_cost_of_integral

end LeanProofs.IPRA.Analysis.RationalCyclicAction
