import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitLinks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRecovery

/-! # Fixed-space intertwining on exact rational lifts

The two integral matrices are related by the exact change of frame.
The action reads their residues at the signature depth. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect subst_integralRect matEq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p a m h z b V d y E X Y : PTm n}

def liftLinkRow (A : PTm 2) (p a m h z b V d y E X : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let Z := Syn.shift z
  let k := signatureDepth K M H
  let q := pw P k
  let u := localPack P k M M (Syn.shift X)
  let v := localPack P k M M (var 0)
  Fm.all (integralRect P (var 0) M M ⟶ basisChange q M v (frameInverse q M M v) ⟶
    matEq (Syn.shift X) (pieceScaled P K M Z (var 0)) M M ⟶
    linksFixed A P K M H Z (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift E)
      (inst2 A u (Syn.shift y)) (inst2 A v (Syn.shift y)))

def linksLifts (A : PTm 2) (p a m h z b V d y E : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let k := signatureDepth K M H
  let q := pw P k
  let u := localPack P k M M (var 0)
  Fm.all (integralRect P (var 0) M M ⟶ basisChange q M u (frameInverse q M M u) ⟶
    liftLinkRow A P K M H (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y)
      (Syn.shift E) (var 0))

ipra_subst liftLinkRow [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_basisChange,
  subst_frameInverse,subst_signatureDepth,subst_ap2,subst_localPack,subst_matEq,subst_pieceScaled,
  subst_linksFixed,subst_inst2]
ipra_subst linksLifts [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_basisChange,
  subst_frameInverse,subst_signatureDepth,subst_ap2,subst_localPack,subst_liftLinkRow]

theorem linksLifts.atPair (l : Γ ⊢[PRAAx] linksLifts A p a m h z b V d y E)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (bx : let k := signatureDepth a m h
      let q := pw p k
      let u := localPack p k m m X
      Γ ⊢[PRAAx] basisChange q m u (frameInverse q m m u))
    (by' : let k := signatureDepth a m h
      let q := pw p k
      let v := localPack p k m m Y
      Γ ⊢[PRAAx] basisChange q m v (frameInverse q m m v))
    (eq : Γ ⊢[PRAAx] matEq X (pieceScaled p a m z Y) m m) :
    let k := signatureDepth a m h
    Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E
      (inst2 A (localPack p k m m X) y) (inst2 A (localPack p k m m Y) y) := by
  dsimp only at bx by' ⊢
  ipra_specialize l at X as row with [ix,bx] using [linksLifts,subst_integralRect,
    subst_basisChange,subst_frameInverse,subst_signatureDepth,subst_ap2,subst_localPack,
    subst_liftLinkRow]
  ipra_elim row at Y with [iy,by',eq] using [liftLinkRow,subst_integralRect,subst_basisChange,
    subst_frameInverse,subst_signatureDepth,subst_ap2,subst_localPack,subst_matEq,subst_pieceScaled,
    subst_linksFixed,subst_inst2]

#print axioms subst_liftLinkRow
#print axioms subst_linksLifts
#print axioms linksLifts.atPair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
