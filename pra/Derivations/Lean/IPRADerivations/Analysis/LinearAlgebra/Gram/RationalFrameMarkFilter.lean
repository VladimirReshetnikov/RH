import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkSelection

/-! # Read the form and scalar action before selecting any rows -/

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

open OrbitMap (coordinateData coordinateAction)
open FrameChoice (Representative imageChecks admissible_of_image)

variable {R : Coordinates q} {V : Representative q}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
variable {T : Chart q} {U : Representative (q+1)} {Δ : List (Fm PTm (q+1))}

open RationalIntegralBlocks (integerRect subst_integerRect)
variable {g u m : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_nonzero_iff)
open LeanProofs.IPRA.Foundations.PackedRows (context)

def candidateForm (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (N n : PTm q) :=
  let z := Syn.shift T.address
  let tag := pairT (Syn.shift (context N)) (C.liftScore T U n)
  metric (inst2 T.forms U.index tag)
    (Syn.shift n * inst1 C.complement.degree z) (inst1 C.motion.dimension z)

def candidateAction (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (x n : PTm q) :=
  let z := T.address
  let act := coordinateAction T.coords (inst1 C.complement.fieldData z) T.conjugation n
    (inst1 C.motion.dimension z) (inst1 C.complement.degree z)
  let row := pairT (var 0) (Syn.shift x)
  transportedAction (Syn.shift act) U.matrix (C.frameSize (Syn.shift n) row)
    (inst1 C.complement.degree row)

def candidateMark (C : FrameLattices) (g u m : PTm q) (T : Chart q) (U : Representative (q+1))
    (N x n : PTm q) :=
  let z := Syn.shift T.address
  hasMarkB (Syn.shift g) (Syn.shift u) (C.candidateForm T U N n) (C.candidateAction T U x n)
    U.matrix (Syn.shift T.columns) (inst1 C.motion.level z) (C.frameSize (Syn.shift n) z)
    (Syn.shift n) (inst1 C.complement.degree z) (Syn.shift m)

theorem markedRows_eq (C : FrameLattices) (g u m : PTm q) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x n : PTm q) :
    C.markedRows g u m T U K N x n =
      onRows K N x (formula (C.candidateMark g u m T U N x n)) := rfl

#print axioms markedRows_eq

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
