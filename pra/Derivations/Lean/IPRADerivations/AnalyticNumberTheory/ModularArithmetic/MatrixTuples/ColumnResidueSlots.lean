import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotTableAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCayleyFactors

/-! # Simultaneous lifting of a tuple of invertible matrices

A single isometry realizes all entries of a valid tuple at the
given prime. The family of projectors is independent of the tuple.
Each read uses the column encoding of the corresponding entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (rationalLift subst_rationalLift liftInverse subst_liftInverse localPack)
open RationalDoubleCoset (traceBasis slotProjector subst_slotProjector slotReads
  slotTable subst_slotTable slotData slot_table_isometry slot_table_read localIsometry)
open RationalLocalCayley (subst_factored)
open RationalMatrixAlgebra (subst_integralRect)
open RationalMatrixValuation (intertwinesAt subst_intertwinesAt)
open RationalSplitColumn (readRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2} {p E a C m h f s t j : PTm n}

def slotWord (p m t j : PTm n) := code p m (Tuple.get p m t j)
def slotMatrix (p m t j : PTm n) := rationalLift p m m (slotWord p m t j)
def tupleArgs (p m t : PTm n) := pairT (pairT p m) t

def tupleMatrices : PTm 2 :=
  let pm := fstT (var 1)
  slotMatrix (fstT pm) (sndT pm) (sndT (var 1)) (var 0)

def tupleInverses : PTm 2 :=
  let pm := fstT (var 1)
  liftInverse (fstT pm) (sndT pm) tupleMatrices

def tupleLift (S : PTm 2) (p E C m h f s t : PTm n) :=
  slotTable S tupleMatrices tupleInverses p E C m h f s (tupleArgs p m t)

def projectors (S : PTm 2) (p E a C h f s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    slotProjector (Syn.shift p) (Syn.shift E) (Syn.shift a) (Syn.shift C)
      (inst2 S (var 0) (Syn.shift s)) (Syn.shift h))

ipra_subst slotWord [subst_code,Tuple.subst_get]
ipra_subst slotMatrix [subst_rationalLift,subst_slotWord]
ipra_subst tupleArgs [subst_pairT]
ipra_subst tupleLift [subst_slotTable,subst_tupleArgs]
ipra_subst projectors [subst_slotProjector,subst_inst2]

theorem tuple_matrix (p m t j : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleMatrices j (tupleArgs p m t) ≐ slotMatrix p m t j := by
  ipra_eval! [tupleMatrices,tupleArgs,subst_slotMatrix]

theorem tuple_inverse (p m t j : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleInverses j (tupleArgs p m t) ≐ liftInverse p m (slotMatrix p m t j) := by
  ipra_eval! [tupleInverses,tupleMatrices,tupleArgs,subst_liftInverse,subst_slotMatrix]

theorem tuple_slot_data (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p)
    (u : Γ ⊢[PRAAx] Tuple.valid p m f t) (q : Γ ⊢[PRAAx] projectors S p E a C h f s) :
    Γ ⊢[PRAAx] slotData S tupleMatrices tupleInverses p E a C m h f s (tupleArgs p m t) := by
  unfold slotData
  ipra_enter [hi] with [hp,hm,room,u] using [subst_prime,Tuple.subst_valid,subst_slotProjector,
    subst_inst2,subst_integralRect,subst_factored,subst_tupleArgs]
  ipra_rw [tuple_matrix,tuple_inverse] using [subst_slotProjector,subst_integralRect,subst_factored]
  have c := unit_cayley hp hm room (Tuple.get_unit u hi)
  exact .andI (q.allOpen.wk.impE hi) (.andI c.andE₂.andE₁.andE₁ c.andE₂.andE₂)

theorem tuple_isometry (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (u : Γ ⊢[PRAAx] Tuple.valid p m f t) (q : Γ ⊢[PRAAx] projectors S p E a C h f s) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (tupleLift S p E C m h f s t) :=
  slot_table_isometry hp b (tuple_slot_data hp hm room u q)

theorem tuple_read {L : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (u : Γ ⊢[PRAAx] Tuple.valid p m f t) (q : Γ ⊢[PRAAx] projectors S p E a C h f s)
    (r : Γ ⊢[PRAAx] slotReads S p E C h f s L j) (hj : Γ ⊢[PRAAx] lt j f) :
    let A := slotMatrix p m t j
    Γ ⊢[PRAAx] intertwinesAt p one (readRow m h L) A (tupleLift S p E C m h f s t) m (m*h) ⋏
      localPack p one m m A ≐ slotWord p m t j := by
  have read := slot_table_read hp b (tuple_slot_data hp hm room u q) r hj
  ipra_rw [tuple_matrix] at read using [subst_intertwinesAt,subst_slotTable]
  exact .andI read (unit_cayley hp hm room (Tuple.get_unit u hj)).andE₁

#print axioms subst_slotWord
#print axioms subst_slotMatrix
#print axioms subst_tupleArgs
#print axioms subst_tupleLift
#print axioms subst_projectors
#print axioms tuple_matrix
#print axioms tuple_inverse
#print axioms tuple_slot_data
#print axioms tuple_isometry
#print axioms tuple_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
