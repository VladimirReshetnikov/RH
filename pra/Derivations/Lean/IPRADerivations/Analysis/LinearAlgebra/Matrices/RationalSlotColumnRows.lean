import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOperators

/-! # Replacing a pair of trace columns in a slot test

The row-space condition depends only on the rational entries of
the two columns. This allows different formulas for the columns
and different matrix dimensions on each side. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total total_product)
open RationalInnerInverse (inRows_of_matEq subst_inRows)
open RationalMatrixAlgebra
open RationalMatrixAverages (traceColumn)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalProjectedEnergy.Regular
open RationalTensorPower (slotRows slotRows_at subst_slotRows subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2}
  {q p d f X Y X' Y' l S A B m r x y : PTm n}

theorem slotRows_congr (e : Γ ⊢[PRAAx] matEq X Y l (pw m f*B))
    (rows : Γ ⊢[PRAAx] slotRows Y S l m f B) :
    Γ ⊢[PRAAx] slotRows X S l m f B := by
  unfold slotRows
  ipra_enter [hj] with [e,rows] using [subst_matEq,subst_ap2,subst_inRows,subst_tensorSlot,subst_slotRows]
  exact inRows_of_matEq e (slotRows_at rows hj)

theorem leftSlotRows_congr (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] matEq X X' (total q p d f) l)
    (b : Γ ⊢[PRAAx] matEq Y Y' (total q p d f) l) :
    Γ ⊢[PRAAx] matEq (leftSlotRows q p d f X Y l) (leftSlotRows q p d f X' Y' l)
      l (pw (Tuple.total q d one) f*Tuple.total p d f) := by
  have e := matMul_congr_left (leftSlotOrder q p d f) l (total q p d f) (total q p d f)
    (transpose_congr_matEq (matSub_congr_matEq a b))
  have size := (total_product d f hq hp).eqTrans (congrMul (Tuple.total_power d f hq) (.eqRefl _))
  ipra_rw [← size] using [subst_matEq]
  exact e

theorem slotOperatorRows_of_columns (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] matEq (traceColumn U (total q p d f) A m x) X (total q p d f) one)
    (b : Γ ⊢[PRAAx] matEq (traceColumn V (total q p d f) B r y) Y (total q p d f) one)
    (rows : Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f X Y one) S one (Tuple.total q d one) f
      (Tuple.total p d f)) :
    Γ ⊢[PRAAx] slotOperatorRows U V q p d f S A B m r x y :=
  slotRows_congr (leftSlotRows_congr hq hp a b) rows

#print axioms slotRows_congr
#print axioms leftSlotRows_congr
#print axioms slotOperatorRows_of_columns

end LeanProofs.IPRA.Analysis
