import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarModelInputs
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarModelData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleInput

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
  forms : PTm 2
  decode : PTm 2
  context : PTm n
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


def commonData (C : FrameLattices) (T : Chart q) (N : PTm q) : Data q :=
  let K := coordinateAction T.coords (inst1 C.complement.fieldData T.address)
    T.conjugation N (inst1 C.motion.dimension T.address) (inst1 C.complement.degree T.address)
  ⟨T.forms, T.decode, T.context, K, T.columns, T.pad, T.padImage, T.padWidth,
    T.frameCoeff, T.padCoeff, T.selector, T.top, T.mark, T.width⟩

def rowCoordinates (R : Coordinates q) : Coordinates (q+1) :=
  ⟨Syn.shift R.rank, Syn.shift R.embedding, Syn.shift R.projection,
    Syn.shift R.coefficients, Syn.shift R.twist⟩

theorem common_action (T : Chart q) (N : PTm q) (C : FrameLattices) :
    (overRow (C.commonData T N)).action =
      coordinateAction (rowCoordinates T.coords)
        (inst1 C.complement.fieldData (Syn.shift T.address)) (Syn.shift T.conjugation)
        (Syn.shift N) (inst1 C.motion.dimension (Syn.shift T.address))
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
