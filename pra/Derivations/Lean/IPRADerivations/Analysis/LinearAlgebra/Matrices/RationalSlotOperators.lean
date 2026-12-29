import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowWitness
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceColumnComparison

/-! # Comparing arbitrary operators by marked slots

The central kernel and the two weighted projections stay fixed as
the operators vary. Only the row test depends on the operators.
The two action spaces can have different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total args)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra (matEq subst_matEq matMul subst_matMul sameModuloRows_intro)
open RationalMatrixAverages (weighted subst_weighted traceColumn subst_traceColumn)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalTensorPower (span subst_span slotRows subst_slotRows killsSlots_of_slotRows killsSlots_span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c U V : PTm 2} {q p d f w H J m r x y S C X Y : PTm n}

def slotComparison (c U V : PTm 2) (q p d f w H J m r x y S C : PTm n) :=
  let N := total q p d f
  let M := Tuple.total q d one
  let K := centralKernel c N (args q p d f) w
  let L := liftLeftTest q p d f (complementTest q d f (span C M M))
  le two q ⋏ le two p ⋏ central c N (args q p d f) w ⋏ idempotent K (one*N) ⋏
  matEq H (weighted c U N w x m) m m ⋏ matEq J (weighted c V N w y r) r r ⋏
  matEq (matMul L K N N N) (zeroMat N N) N N ⋏ matEq (matMul S C M M M) (zeroMat M M) M M

def slotOperatorRows (U V : PTm 2) (q p d f S X Y m r x y : PTm n) :=
  let N := total q p d f
  let D := leftSlotRows q p d f (traceColumn U N X m x) (traceColumn V N Y r y) one
  slotRows D S one (Tuple.total q d one) f (Tuple.total p d f)

ipra_subst slotComparison [subst_total,Tuple.subst_total,Simultaneous.subst_args,subst_centralKernel,
  subst_liftLeftTest,subst_complementTest,subst_span,subst_central,subst_idempotent,
  PTm.subst_mul,subst_matEq,subst_weighted,subst_matMul,subst_zeroMat]
ipra_subst slotOperatorRows [subst_slotRows,subst_leftSlotRows,subst_traceColumn,subst_total,
  Tuple.subst_total]

theorem compare_slot_operators (data : Γ ⊢[PRAAx] slotComparison c U V q p d f w H J m r x y S C)
    (rows : Γ ⊢[PRAAx] slotOperatorRows U V q p d f S X Y m r x y) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul X H m m m) m) (matTrace (matMul Y J r r r) r) := by
  dsimp only [slotComparison] at data
  ipra_rcases data as ⟨hq,hp,hc,idem,h,h',kill,e⟩
  unfold slotOperatorRows at rows
  have v := killsSlots_span (killsSlots_of_slotRows rows e)
  exact compare_kernel_traces hq hp hc idem h h' kill
    (sameModuloRows_intro (differByRows_of_killsSlots hq hp v))

#print axioms compare_slot_operators

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
