import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarModelInputs
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarModelData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedEntry

/-! # Build the common frame action at one reference address -/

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

open OrbitMap (coordinateAction subst_frameScalars subst_restrictAction)

/-- One chart for a list of representatives. Its action is computed at a
fixed address before we introduce the index of an individual list entry. -/
structure Chart (n : ℕ) where
  coords : Coordinates n
  conjugation : PTm n
  address : PTm n
  /-- Class index and packed list context determine the form. -/
  forms : PTm 2
  columns : PTm n
  pad : PTm n
  padImage : PTm n
  padWidth : PTm n
  frameCoeff : PTm n
  padCoeff : PTm n
  selector : PTm n
  top : PTm n
  mark : PTm n
  width : PTm n

open LeanProofs.IPRA.Foundations.PackedRows (context rowDecoder)
open FrameChoice (Representative)

def frameSize (C : FrameLattices) (n x : PTm q) :=
  let p := n * inst1 C.complement.degree x
  p + (inst1 C.motion.dimension x + p)

def imageKey (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (n x : PTm q) :=
  let y := pairT (var 0) (Syn.shift x)
  columnKey U.matrix (Syn.shift T.columns) (inst1 C.motion.level y)
    (C.frameSize (Syn.shift n) y) (Syn.shift n)

def commonData (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) : Data q :=
  let decode := rowDecoder K x (C.imageKey T U n x) U.matrix
  let action := coordinateAction T.coords (inst1 C.complement.fieldData T.address)
    T.conjugation n (inst1 C.motion.dimension T.address) (inst1 C.complement.degree T.address)
  ⟨T.forms, decode, context N, action, T.columns, T.pad, T.padImage, T.padWidth,
    T.frameCoeff, T.padCoeff, T.selector, T.top, T.mark, T.width⟩

def rowCoordinates (R : Coordinates q) : Coordinates (q+1) :=
  ⟨Syn.shift R.rank, Syn.shift R.embedding, Syn.shift R.projection,
    Syn.shift R.coefficients, Syn.shift R.twist⟩

theorem common_action (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) (C : FrameLattices) :
    (overRow (C.commonData T U K N x n)).action =
      coordinateAction (rowCoordinates T.coords)
        (inst1 C.complement.fieldData (Syn.shift T.address)) (Syn.shift T.conjugation)
        (Syn.shift n) (inst1 C.motion.dimension (Syn.shift T.address))
        (inst1 C.complement.degree (Syn.shift T.address)) := by
  simp only [overRow,Data.reindex,commonData,coordinateAction,Coordinates.action,subst_frameScalars,
    subst_restrictAction,subst_evaluator,PTm.subst_mul,subst_inst1]
  rfl

theorem action_at_row {R : Coordinates q}
    (e : Γ ⊢[PRAAx] D.action ≐ coordinateAction R (inst1 C.complement.fieldData z) J N
      (inst1 C.motion.dimension z) (inst1 C.complement.degree z))
    (same : Γ ⊢[PRAAx] OrbitMap.shared C.motion C.complement x z)
    (field : Γ ⊢[PRAAx] inst1 C.complement.fieldData z ≐ inst1 C.complement.fieldData x) :
    Γ ⊢[PRAAx] D.action ≐ coordinateAction R (inst1 C.complement.fieldData x) J N
      (inst1 C.motion.dimension x) (inst1 C.complement.degree x) := by
  have deg := same.andE₁
  have dim := same.andE₂.andE₁
  refine e.eqTrans ?_
  unfold coordinateAction Coordinates.action
  ipra_rw [field,dim,deg] using [subst_frameScalars,subst_restrictAction,subst_evaluator]

#print axioms common_action
#print axioms action_at_row

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
