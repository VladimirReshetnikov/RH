import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Finite tables of prescribed local actions

The selector program S reads its own data s. The matrix program A
and its inverse V share the argument y. Their product construction
requires no common denominator for the different lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalLiftChainExchange (matProd subst_matProd)
open RationalLocalCayley (factored subst_factored)
open RationalMatrixAlgebra (integralRect subst_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotArgs (p E C m h s y : PTm n) :=
  pairT (pairT (m*h) p) (pairT (pairT E C) (pairT (pairT m h) (pairT s y)))

def slotSize : PTm 1 := fstT (fstT (var 0))

def slotRows (S A V : PTm 2) : PTm 2 :=
  let i := var 0
  let p := sndT (fstT (var 1))
  let T := fstT (sndT (var 1))
  let d := fstT (sndT (sndT (var 1)))
  let t := sndT (sndT (sndT (var 1)))
  slotLift p (fstT T) (sndT T) (inst2 S i (fstT t)) (sndT d)
    (inst2 A i (sndT t)) (inst2 V i (sndT t)) (fstT d)

def slotTable (S A V : PTm 2) (p E C m h N s y : PTm n) :=
  matProd (slotRows S A V) slotSize N (slotArgs p E C m h s y)

ipra_subst slotArgs [subst_pairT]
ipra_subst slotTable [subst_matProd,subst_slotArgs]

theorem slot_size (p E C m h s y : PTm n) :
    Γ ⊢[PRAAx] inst1 slotSize (slotArgs p E C m h s y) ≐ m*h := by
  simp only [slotSize,inst1,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_eval! [slotArgs]

theorem slot_row (S A V : PTm 2) (p E C m h s y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (slotRows S A V) i (slotArgs p E C m h s y) ≐
      slotLift p E C (inst2 S i s) h (inst2 A i y) (inst2 V i y) m := by
  ipra_eval! [slotRows,slotArgs,subst_slotLift,subst_inst2]

def slotData (S A V : PTm 2) (p E a C m h N s y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    slotProjector (Syn.shift p) (Syn.shift E) (Syn.shift a) (Syn.shift C)
      (inst2 S (var 0) (Syn.shift s)) (Syn.shift h) ⋏
    integralRect (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m) ⋏
    factored (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (inst2 V (var 0) (Syn.shift y))
      (Syn.shift m))

def slotReads (S : PTm 2) (p E C h N s L j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    slotOn (Syn.shift p) (Syn.shift E) (Syn.shift C) (inst2 S (var 0) (Syn.shift s))
      (Syn.shift h) (Syn.shift L) (eqb (var 0) (Syn.shift j)))

ipra_subst slotData [subst_slotProjector,subst_inst2,subst_integralRect,subst_factored]
ipra_subst slotReads [subst_slotOn,subst_inst2,subst_eqb]

variable {S A V : PTm 2} {p E a C m h N s y L j i : PTm n}

theorem slot_data_at (d : Γ ⊢[PRAAx] slotData S A V p E a C m h N s y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] slotProjector p E a C (inst2 S i s) h ⋏ integralRect p (inst2 A i y) m m ⋏
      factored p (inst2 A i y) (inst2 V i y) m := by
  ipra_specialize d at i as u with [hi] using
    [slotData,subst_slotProjector,subst_inst2,subst_integralRect,subst_factored]
  exact u

theorem slot_reads_at (r : Γ ⊢[PRAAx] slotReads S p E C h N s L j) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] slotOn p E C (inst2 S i s) h L (eqb i j) := by
  ipra_specialize r at i as u with [hi] using [slotReads,subst_slotOn,subst_inst2,subst_eqb]
  exact u

#print axioms subst_slotArgs
#print axioms subst_slotTable
#print axioms slot_size
#print axioms slot_row
#print axioms subst_slotData
#print axioms subst_slotReads
#print axioms slot_data_at
#print axioms slot_reads_at

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
