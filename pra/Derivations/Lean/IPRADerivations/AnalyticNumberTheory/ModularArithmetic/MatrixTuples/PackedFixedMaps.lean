import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedProducts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityInvariant

/-! # Inverse maps on fixed spaces

A map taking every fixed matrix to the opposite fixed space
with a left inverse there can be tested on the sum itself.
Doing this in both directions yields the two required products. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matMul matEq subst_matMul subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A t u : PTm 2}
  {p a m h z b V d y s v W T j E D X : PTm n}

def mapsFixed (t u A : PTm 2) (p a m h z b V d y E D : PTm n) :=
  let fix := fun f M => fixedAtIdentity f A (Syn.shift p) (Syn.shift a) (Syn.shift m)
    (Syn.shift h) (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) M
  let l := Syn.shift d
  let Y := matMul (Syn.shift E) (var 0) l l l
  Fm.all (fix t (var 0) ⟶ fix u Y ⋏ matEq (matMul (Syn.shift D) Y l l l) (var 0) l l)

ipra_subst mapsFixed [Syn.shift_subst,Syn.subst_shift,subst_fixedAtIdentity,subst_matEq,subst_matMul]

theorem mapsFixed.atMatrix (f : Γ ⊢[PRAAx] mapsFixed t u A p a m h z b V d y E D)
    (x : Γ ⊢[PRAAx] fixedAtIdentity t A p a m h z b V d y X) :
    Γ ⊢[PRAAx] fixedAtIdentity u A p a m h z b V d y (matMul E X d d d) ⋏
      matEq (matMul D (matMul E X d d d) d d d) X d d := by
  ipra_elim f at X with [x] using [mapsFixed,subst_fixedAtIdentity,subst_matEq,subst_matMul]

theorem pieceClass.mapsFixedImages (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (l : Γ ⊢[PRAAx] mapsFixed targetTag sourceTag A p a m h z b V d y E D)
    (r : Γ ⊢[PRAAx] mapsFixed sourceTag targetTag A p a m h z b V d y D E) :
    Γ ⊢[PRAAx] mapsFixedImages A p a m h z b V d y E D := by
  have f := mapsFixed.atMatrix l (pieceClass.targetFixed b V hp c act)
  have g := mapsFixed.atMatrix r (pieceClass.sourceFixed b V hp c act)
  exact ipra_and [f.andE₁,g.andE₁,g.andE₂,f.andE₂]

#print axioms mapsFixed.atMatrix
#print axioms pieceClass.mapsFixedImages

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
