import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityInvariant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransferAt

/-! # Intertwining restricted to the target fixed space

Only vectors fixed by the target identity fibre need to be
tested. In particular this applies to every column of its sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A : PTm 2}
  {p a m h z b V d y s v W T j E P Q : PTm n}

def linksFixed (A : PTm 2) (p a m h z b V d y E P Q : PTm n) :=
  let l := Syn.shift d
  let f := Syn.shift E
  Fm.all (fixedAtIdentity targetTag A (Syn.shift p) (Syn.shift a) (Syn.shift m)
    (Syn.shift h) (Syn.shift z) (Syn.shift b) (Syn.shift V) l (Syn.shift y) (var 0) ⟶
    matEq (matMul (Syn.shift P) (matMul f (var 0) l l l) l l l)
      (matMul f (matMul (Syn.shift Q) (var 0) l l l) l l l) l l)

ipra_subst linksFixed [Syn.shift_subst,Syn.subst_shift,subst_fixedAtIdentity,subst_matEq,subst_matMul]

theorem linksFixed.onTarget (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (link : Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E P Q) :
    Γ ⊢[PRAAx] linksTarget A p a m h z b V d y E P Q := by
  have fixed := pieceClass.targetFixed b V hp c act
  unfold linksTarget
  ipra_elim link at (actionSum targetTag A p a m h z b V d y) with [fixed] using
    [linksFixed,subst_fixedAtIdentity,subst_matEq,subst_matMul]

#print axioms linksFixed.onTarget

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
