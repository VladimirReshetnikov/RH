import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOrderLookup

/-! # Reading a difference of traces in tensor order

At each tensor index the two traces use the same group element.
The numbers of regular copies may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans subtract subst_subtract
  subtract_rationalEq_congr)
open RationalMatrixAlgebra (matMul subst_matMul matEq_at)
open RationalMatrixAverages (traceColumn_at)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g j : PTm n}

def shiftedTrace (q p d f a X g : PTm n) :=
  let N := total q p d f
  let U := inst2 Span.columnActions g (data a N (args q p d f))
  matTrace (matMul U X (a*N) (a*N) (a*N)) (a*N)

def shiftedTraceDifference (q p d f a b X Y g : PTm n) :=
  subtract (shiftedTrace q p d f a X g) (shiftedTrace q p d f b Y g)

ipra_subst shiftedTrace [subst_matTrace,subst_matMul,subst_inst2,subst_data,subst_total,subst_args]
ipra_subst shiftedTraceDifference [subst_subtract,subst_shiftedTrace]

theorem shiftedColumn_trace (a X : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] rationalEq (cell (shiftedColumn q p d f a X) g zero) (shiftedTrace q p d f a X g) :=
  rationalEq_trans (rationalEq_symm (matEq_at (traceColumn_eq_shifted d f a X hq hp) hg (le_refl one)))
    (rationalEq_of_eq (traceColumn_at Span.columnActions X _ _ hg))

theorem leftSlotRows_shifted (a b X Y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (leftSlotRows q p d f (shiftedColumn q p d f a X) (shiftedColumn q p d f b Y) one) zero j)
      (shiftedTraceDifference q p d f a b X Y (leftSlotIndex q p d f j)) := by
  have hg := leftSlotIndex_lt hq hp hj
  refine rationalEq_trans (leftSlotRows_at hq hp (le_refl one) hj) (rationalEq_of_eq ?_)
  exact (matSub_at _ _ _ _ _ _ hg (le_refl one)).eqTrans
    (subtract_rationalEq_congr (shiftedColumn_trace a X hq hp hg) (shiftedColumn_trace b Y hq hp hg))

#print axioms shiftedColumn_trace
#print axioms leftSlotRows_shifted

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
