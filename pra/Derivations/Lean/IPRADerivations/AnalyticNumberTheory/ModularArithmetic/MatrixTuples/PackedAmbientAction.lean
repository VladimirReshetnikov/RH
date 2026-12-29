import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrincipalRanges
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAmbientPair

/-! # A common action at a deeper congruence level

The two copies of the level space embed by S and T, with retractions
C and D. On a pair of exactly related units, the higher action must
induce the two respective level actions on these copies. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixFamilies (ambientPair subst_ambientPair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A H : PTm 2}
  {p a m h z l d y w S C T D X Y : PTm n}

def ambientRow (A H : PTm 2) (p a m h z l d y w S C T D X : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let J := Syn.shift h
  let k := signatureDepth K M J
  let L := Syn.shift X
  let f := fun U => inst2 A (localPack P k M M U) (Syn.shift y)
  Fm.all (liftedUnit P k M (var 0) ⟶ matEq L (pieceScaled P K M (Syn.shift z) (var 0)) M M ⟶
    ambientPair (Syn.shift d) (Syn.shift l) (Syn.shift S) (Syn.shift C) (Syn.shift T) (Syn.shift D)
      (deepAction H P K M J (Syn.shift w) L) (f L) (f (var 0)))

def ambientAction (A H : PTm 2) (p a m h z l d y w S C T D : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let J := Syn.shift h
  Fm.all (liftedUnit P (signatureDepth K M J) M (var 0) ⟶
    ambientRow A H P K M J (Syn.shift z) (Syn.shift l) (Syn.shift d) (Syn.shift y) (Syn.shift w)
      (Syn.shift S) (Syn.shift C) (Syn.shift T) (Syn.shift D) (var 0))

ipra_subst ambientRow [Syn.shift_subst,Syn.subst_shift,subst_liftedUnit,subst_signatureDepth,
  subst_matEq,subst_pieceScaled,subst_ambientPair,subst_deepAction,subst_inst2,subst_localPack]
ipra_subst ambientAction [Syn.shift_subst,Syn.subst_shift,subst_liftedUnit,subst_signatureDepth,
  subst_ambientRow]

theorem ambientAction.atPair (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (x : Γ ⊢[PRAAx] liftedUnit p (signatureDepth a m h) m X)
    (v : Γ ⊢[PRAAx] liftedUnit p (signatureDepth a m h) m Y)
    (eq : Γ ⊢[PRAAx] matEq X (pieceScaled p a m z Y) m m) :
    let f := fun U => inst2 A (localPack p (signatureDepth a m h) m m U) y
    Γ ⊢[PRAAx] ambientPair d l S C T D (deepAction H p a m h w X) (f X) (f Y) := by
  dsimp only
  ipra_specialize u at X as row with [x] using [ambientAction,subst_liftedUnit,subst_signatureDepth,
    subst_ambientRow]
  ipra_elim row at Y with [v,eq] using [ambientRow,subst_liftedUnit,subst_signatureDepth,
    subst_matEq,subst_pieceScaled,subst_ambientPair,subst_deepAction,subst_inst2,subst_localPack]

#print axioms ambientAction.atPair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
