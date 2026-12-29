import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSpan

/-! # Comparing two slot rows through a common column

The two comparisons can use independent row-space witnesses. Their
difference cancels the common column before the slot reordering. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_common_right
  matMul_sub_left transpose_matSub)
open RationalMatrixTranspose (transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y l S b : PTm n}

namespace RationalInnerInverse

theorem inRows_sub {m : PTm n}
    (x : Γ ⊢[PRAAx] inRows S X b m l) (y : Γ ⊢[PRAAx] inRows S Y b m l) :
    Γ ⊢[PRAAx] inRows S (matSub X Y l m) b m l := by
  unfold inRows at x y
  exact rows_of_factor (matEq_trans (matSub_congr_matEq x y)
    (matEq_symm (matMul_sub_left _ _ S l b m)))

#print axioms inRows_sub

end RationalInnerInverse

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total total_product)
open RationalInnerInverse (inRows inRows_of_matEq inRows_sub)

theorem leftSlotRows_sub (q p d f X Y C l : PTm n) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (leftSlotRows q p d f X Y l)
      (matSub (leftSlotRows q p d f X C l) (leftSlotRows q p d f Y C l) l N) l N := by
  intro N
  have e := matEq_trans (transpose_congr_matEq (matEq_symm (matSub_common_right (Γ := Γ) X Y C N l)))
    (transpose_matSub _ _ N l)
  exact matEq_trans (matMul_congr_left (leftSlotOrder q p d f) l N N e)
    (matMul_sub_left _ _ _ l N N)

theorem leftSlotRows_inRows {q p d f C : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (x : Γ ⊢[PRAAx] inRows S (leftSlotRows q p d f X C l) b (pw (Tuple.total q d one) f*Tuple.total p d f) l)
    (y : Γ ⊢[PRAAx] inRows S (leftSlotRows q p d f Y C l) b (pw (Tuple.total q d one) f*Tuple.total p d f) l) :
    Γ ⊢[PRAAx] inRows S (leftSlotRows q p d f X Y l) b (pw (Tuple.total q d one) f*Tuple.total p d f) l := by
  refine inRows_of_matEq ?_ (inRows_sub x y)
  have size := (total_product d f hq hp).eqTrans (congrMul (Tuple.total_power d f hq) (.eqRefl _))
  ipra_rw [← size] using [subst_matEq,subst_matSub]
  exact leftSlotRows_sub q p d f X Y C l

#print axioms leftSlotRows_sub
#print axioms leftSlotRows_inRows

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
