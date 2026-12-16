import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceSeparation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMinima
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameComparisonTable
import IPRADerivations.Foundations.BoundedRowPairs

/-! # Use the same lift program on both sides of a comparison -/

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

def atRow (L : Lift (q+1)) (σ : Fin (q+1) → PTm (q+2)) : Lift (q+2) :=
  ⟨Syn.subst σ L.index, Syn.subst σ L.matrix, Syn.subst σ L.reduction,
    Syn.subst σ L.step, Syn.subst σ L.action, Syn.subst σ L.middle⟩

def leftLift (L : Lift (q+1)) := atRow L (fun i => var i.succ)
def rightLift (L : Lift (q+1)) := atRow L holdSecond

/-- Both predicates read the same context and the same anchor addresses. -/
def atPair {α : Type} (C : FrameLattices) (K : PTm 2) (N x b n j f : PTm q)
    (use : PTm q → PTm q → PTm q → PTm q → PTm q → α) (i k : PTm q) :=
  use n (pairT i x) (pairT k x)
    (pairT (C.words.anchor K N x b n j f i) x)
    (pairT (C.words.secondAnchor K N x b n j f i) x)

def pairData (C : FrameLattices) (D : Data (q+2)) (L : Lift (q+1)) (K : PTm 2)
    (N x b n j f : PTm q) :=
  let up := fun z : PTm q => Syn.shift (Syn.shift z)
  C.atPair K (up N) (up x) (up b) (up n) (up j) (up f)
    (geometry D (leftLift L) (rightLift L) C.closing C.motion C.lift C.padding C.complement C.isotropic)
    (var 1) (var 0)

def pairBallot (C : FrameLattices) (D : Data (q+2)) (L : Lift (q+1)) (K : PTm 2)
    (N x b n j f : PTm q) :=
  let up := fun z : PTm q => Syn.shift (Syn.shift z)
  C.atPair K (up N) (up x) (up b) (up n) (up j) (up f)
    (ballotAt D (leftLift L) (rightLift L) C.closing C.motion C.lift C.padding C.complement C.isotropic)
    (var 1) (var 0)

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
