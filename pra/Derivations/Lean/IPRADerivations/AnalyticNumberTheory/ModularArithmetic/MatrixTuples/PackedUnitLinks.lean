import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedLinks

/-! # Fixed-space intertwining for matching units

The condition depends on the frame and the two actions of
a matching residue pair. It is independent of the choice of
partners and of the particular residue cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p a m h z b V d y E X Y : PTm n}

def unitLinkRow (A : PTm 2) (p a m h z b V d y E X : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let e := signatureDepth K M H
  let q := pw P e
  let Z := Syn.shift z
  Fm.all (basisChange q M (var 0) (frameInverse q M M (var 0)) ⟶
    pieceSource P K e M Z (keyMatrix P K M H (Syn.shift X)) ≐
      pieceTarget P K e M Z (keyMatrix P K M H (var 0)) ⟶
    linksFixed A P K M H Z (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift E)
      (inst2 A (Syn.shift X) (Syn.shift y)) (inst2 A (var 0) (Syn.shift y)))

def linksUnits (A : PTm 2) (p a m h z b V d y E : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let q := pw P (signatureDepth K M H)
  Fm.all (basisChange q M (var 0) (frameInverse q M M (var 0)) ⟶
    unitLinkRow A P K M H (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y)
      (Syn.shift E) (var 0))

ipra_subst unitLinkRow [Syn.shift_subst,Syn.subst_shift,subst_basisChange,subst_frameInverse,
  subst_signatureDepth,subst_ap2,subst_pieceSource,subst_pieceTarget,subst_keyMatrix,subst_linksFixed,
  subst_inst2]
ipra_subst linksUnits [Syn.shift_subst,Syn.subst_shift,subst_basisChange,subst_frameInverse,
  subst_signatureDepth,subst_ap2,subst_unitLinkRow]

theorem linksUnits.atPair (l : Γ ⊢[PRAAx] linksUnits A p a m h z b V d y E)
    (bx : let q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X))
    (by' : let q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] basisChange q m Y (frameInverse q m m Y))
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h X) ≐
        pieceTarget p a k m z (keyMatrix p a m h Y)) :
    Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E (inst2 A X y) (inst2 A Y y) := by
  dsimp only at bx by' eq
  ipra_specialize l at X as row with [bx] using [linksUnits,subst_basisChange,subst_frameInverse,
    subst_signatureDepth,subst_ap2,subst_unitLinkRow]
  ipra_elim row at Y with [by',eq] using [unitLinkRow,subst_basisChange,subst_frameInverse,
    subst_signatureDepth,subst_ap2,subst_pieceSource,subst_pieceTarget,subst_keyMatrix,subst_linksFixed,
    subst_inst2]

#print axioms linksUnits.atPair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
