import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCollisionBits
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenRows

/-! # A common score is needed only when the two transformed frames agree -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (holdSecond onRows onRows_compare)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)

open LeanProofs.IPRA.Foundations.BoundedSyntax (preferred preferred_pair formula)

def pairCollision (C : FrameLattices) (K : PTm 2) (N x b n j f : PTm q) :=
  let up := fun t : PTm q => Syn.shift (Syn.shift t)
  C.atPair K (up N) (up x) (up b) (up n) (up j) (up f)
    (OrbitMap.collisionB C.closing C.motion C.lift C.padding C.complement C.isotropic)
    (var 1) (var 0)

def scoreCheck (C : FrameLattices) (K : PTm 2) (N x b n j f : PTm q) (s : PTm (q+1)) :=
  let A := C.pairCollision K N x b n j f
  preferred A A K N x s

theorem scores_of_collision {s : PTm (q+1)} {Δ : List (Fm PTm (q+2))}
    (hi : Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N)))
    (hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N)))
    (ki : Δ ⊢[PRAAx] neg (inst2 K (var 1) (Syn.shift (Syn.shift x)) ≐ zero))
    (kj : Δ ⊢[PRAAx] neg (inst2 K (var 0) (Syn.shift (Syn.shift x)) ≐ zero))
    (left : Δ ⊢[PRAAx] Fm.shift (C.scoreCheck K N x b n j f s))
    (right : Δ ⊢[PRAAx] (C.scoreCheck K N x b n j f s).subst holdSecond) :
    Δ ⊢[PRAAx] formula (C.pairCollision K N x b n j f) ⟶ Syn.shift s ≐ Syn.subst holdSecond s := by
  let A := C.pairCollision K N x b n j f
  have h := preferred_pair (A := A) (B := A) (K := K) (x := x) (s := s) hi hj ki kj left right
  exact .impI (le_antisymm (h.andE₁.wk.impE .hyp0) (h.andE₂.wk.impE .hyp0))

#print axioms scores_of_collision

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
