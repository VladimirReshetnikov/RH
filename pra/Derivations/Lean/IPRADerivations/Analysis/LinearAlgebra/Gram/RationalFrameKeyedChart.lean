import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedChoice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueOrders
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScoreDecoder

/-! # Read each representative at the full residue of its matrix -/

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

open LeanProofs.IPRA.Foundations.PackedRows (rowDecoder context)

def liftScore (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (n : PTm q) :=
  matrixScore U.matrix (inst1 C.motion.level T.address) (C.frameSize n T.address)

def keyedData (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) : Data q :=
  let read := rowDecoder K x (C.liftScore T U n) U.matrix
  {C.commonData T U K N x n with decode := byScore read}

def keyedRow (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) :=
  atScore (overRow (C.keyedData T U K N x n)) (C.liftScore T U n)

def keyedLift (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) :=
  C.rowLift (C.keyedRow T U K N x n) U (Syn.shift n) (pairT (var 0) (Syn.shift x))

def keyedEntry (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n b j f : PTm q) :=
  C.chartEntry (C.keyedRow T U K N x n) U (rowCoordinates T.coords)
    (Syn.shift T.conjugation) (Syn.shift n) (pairT (var 0) (Syn.shift x))
    (Syn.shift T.address) (Syn.shift b) (Syn.shift j) (Syn.shift f)

def keyedReduction (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) :=
  let s := C.liftScore T U n
  inst2 (rowDecoder K x s U.matrix) s (Syn.shift (context N))

theorem keyedRows_read (ok : Γ ⊢[PRAAx] onRows K N x (C.keyedEntry T U K N x n b j f)) :
    Γ ⊢[PRAAx] onRows K N x (correctResidue U.matrix (C.keyedReduction T U K N x n)
      (Syn.shift (inst1 C.motion.level T.address)) (Syn.shift (C.frameSize n T.address))) := by
  unfold keyedEntry at ok
  have integral : Γ ⊢[PRAAx] onRows K N x (integerMatrix U.matrix (Syn.shift (C.frameSize n T.address))) :=
    .allI (.impI (.impI (entry_integer (step_of_all ok))))
  exact score_selection _ integral

#print axioms keyedRows_read

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
