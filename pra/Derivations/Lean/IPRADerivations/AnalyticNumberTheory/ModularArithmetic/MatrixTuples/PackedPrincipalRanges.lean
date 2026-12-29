import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrincipalAction

/-! # Ambient columns fixed by the two principal congruence actions

The source action reads the matrix directly, while the target action
reads it in the scaled frame. Each projection must recover every
column fixed by its corresponding action. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matMul matEq subst_matMul subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H : PTm 2} {p a m h z l d w Z S C T D : PTm n}

def deepAction (H : PTm 2) (p a m h w X : PTm n) :=
  inst2 H (localPack p (a+signatureDepth a m h) m m X) w

ipra_subst deepAction [subst_inst2,subst_localPack,subst_signatureDepth,subst_ap2]

def sourceInvariant (H : PTm 2) (p a m h l d w Z : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let K := Syn.shift h
  let L := Syn.shift l
  let D := Syn.shift d
  let op := deepAction H P A M K (Syn.shift w) (var 0)
  Fm.all (principalLevel P (signatureDepth A M K) M (var 0) ⟶
    matEq (matMul op (Syn.shift Z) L L D) (Syn.shift Z) L D)

def targetInvariant (H : PTm 2) (p a m h z l d w Z : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let K := Syn.shift h
  let L := Syn.shift l
  let D := Syn.shift d
  let op := deepAction H P A M K (Syn.shift w) (pieceScaled P A M (Syn.shift z) (var 0))
  Fm.all (principalLevel P (signatureDepth A M K) M (var 0) ⟶
    matEq (matMul op (Syn.shift Z) L L D) (Syn.shift Z) L D)

ipra_subst sourceInvariant [Syn.shift_subst,Syn.subst_shift,subst_principalLevel,
  subst_signatureDepth,subst_matEq,subst_matMul,subst_deepAction]
ipra_subst targetInvariant [Syn.shift_subst,Syn.subst_shift,subst_principalLevel,
  subst_signatureDepth,subst_matEq,subst_matMul,subst_deepAction,subst_pieceScaled]

def sourceRange (H : PTm 2) (p a m h l d w S C : PTm n) :=
  let L := Syn.shift l
  let D := Syn.shift d
  Fm.all (sourceInvariant H (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h) L D
    (Syn.shift w) (var 0) ⟶
    matEq (matMul (Syn.shift S) (matMul (Syn.shift C) (var 0) D L D) L D D) (var 0) L D)

def targetRange (H : PTm 2) (p a m h z l d w T D : PTm n) :=
  let L := Syn.shift l
  let K := Syn.shift d
  Fm.all (targetInvariant H (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
    (Syn.shift z) L K (Syn.shift w) (var 0) ⟶
    matEq (matMul (Syn.shift T) (matMul (Syn.shift D) (var 0) K L K) L K K) (var 0) L K)

ipra_subst sourceRange [Syn.shift_subst,Syn.subst_shift,subst_sourceInvariant,subst_matEq,subst_matMul]
ipra_subst targetRange [Syn.shift_subst,Syn.subst_shift,subst_targetInvariant,subst_matEq,subst_matMul]

theorem sourceRange.atMatrix (range : Γ ⊢[PRAAx] sourceRange H p a m h l d w S C)
    (inv : Γ ⊢[PRAAx] sourceInvariant H p a m h l d w Z) :
    Γ ⊢[PRAAx] matEq (matMul S (matMul C Z d l d) l d d) Z l d := by
  ipra_elim range at Z with [inv] using [sourceRange,subst_sourceInvariant,subst_matEq,subst_matMul]

theorem targetRange.atMatrix (range : Γ ⊢[PRAAx] targetRange H p a m h z l d w T D)
    (inv : Γ ⊢[PRAAx] targetInvariant H p a m h z l d w Z) :
    Γ ⊢[PRAAx] matEq (matMul T (matMul D Z d l d) l d d) Z l d := by
  ipra_elim range at Z with [inv] using [targetRange,subst_targetInvariant,subst_matEq,subst_matMul]

#print axioms sourceRange.atMatrix
#print axioms targetRange.atMatrix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
