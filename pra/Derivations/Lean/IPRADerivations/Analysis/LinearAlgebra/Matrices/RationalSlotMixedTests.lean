import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraceTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOperators

/-! # Mixed power traces from ordinary slot rows

Test the transported operators on the two original action spaces.
Only positive powers of T occur in the row hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (sameProjectedTraces subst_projectedTrace subst_power)
open RationalEqualizerTrace (mixedOperator subst_mixedOperator mixedTests transport subst_transport
  compare_mixedOperators)
open RationalMatrixAlgebra (subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c U V : PTm 2}
  {q p d f w H J r s x y Z B A T C D E F m N K i j : PTm n}

def slotMixedAt (U V : PTm 2) (q p d f Z A T C D E F m r s x y i K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    slotOperatorRows U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (mixedOperator (Syn.shift A) (Syn.shift T) (Syn.shift C) (Syn.shift D)
        (Syn.shift m) (Syn.shift r) (Syn.shift i) (succ (var 0)))
      (mixedOperator (Syn.shift A) (Syn.shift T) (Syn.shift E) (Syn.shift F)
        (Syn.shift m) (Syn.shift s) (Syn.shift i) (succ (var 0)))
      (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y))

def slotMixedRows (U V : PTm 2) (q p d f Z A T C D E F m r s x y N K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    slotMixedAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift A) (Syn.shift T) (Syn.shift C) (Syn.shift D) (Syn.shift E) (Syn.shift F)
      (Syn.shift m) (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y) (var 0) (Syn.shift K))

ipra_subst slotMixedAt [Syn.subst_shift,Syn.shift_subst,subst_slotOperatorRows,subst_mixedOperator]
ipra_subst slotMixedRows [Syn.subst_shift,Syn.shift_subst,subst_slotMixedAt]

theorem slotMixedRows_at
    (rows : Γ ⊢[PRAAx] slotMixedRows U V q p d f Z A T C D E F m r s x y N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] slotOperatorRows U V q p d f Z (mixedOperator A T C D m r i (succ j))
      (mixedOperator A T E F m s i (succ j)) r s x y := by
  ipra_elim rows at i with [hi] using [slotMixedRows,subst_slotMixedAt]
    at j with [hj] using [slotMixedAt,subst_slotOperatorRows,subst_mixedOperator]

theorem mixedTests_of_slotRows
    (data : Γ ⊢[PRAAx] slotComparison c U V q p d f w H J r s x y Z B)
    (rows : Γ ⊢[PRAAx] slotMixedRows U V q p d f Z A T C D E F m r s x y N K) :
    Γ ⊢[PRAAx] mixedTests A T (transport C H D m r) (transport E J F m s) m N K := by
  unfold mixedTests sameProjectedTraces
  ipra_enter [hi,hj] with [data,rows] using [subst_slotComparison,subst_slotMixedRows,
    subst_rationalEq,subst_projectedTrace,subst_matMul,subst_transport,subst_power]
  exact compare_mixedOperators (compare_slot_operators data (slotMixedRows_at rows hi hj))

#print axioms slotMixedRows_at
#print axioms mixedTests_of_slotRows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
