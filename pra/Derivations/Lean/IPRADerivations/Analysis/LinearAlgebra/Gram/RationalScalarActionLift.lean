import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarActionRows

/-! # Verify a single row from the original coordinates of a representative -/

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

def rowLift (C : FrameLattices) (D : Data q) (V : Representative q) (N x : PTm q) :=
  let h := inst1 C.complement.degree x
  V.lift D (inst1 C.motion.level x) (N*h) (inst1 C.motion.dimension x) N h

def chartEntry (C : FrameLattices) (D : Data q) (V : Representative q) (R : Coordinates q)
    (J N x z b j f : PTm q) :=
  let h := inst1 C.complement.degree x
  let p := N*h
  let d := inst1 C.motion.dimension x
  let M := inst1 C.motion.level x
  let Y := stack (inst1 C.motion.upper x) (inst1 C.motion.middle x) (inst1 C.motion.lower x) p d N
  C.ready x b N j f ⋏
    coordinateData R J C.closing C.motion C.lift C.padding C.complement N x ⋏
    OrbitMap.shared C.motion C.complement x z ⋏
    inst1 C.complement.fieldData z ≐ inst1 C.complement.fieldData x ⋏
    lt two M ⋏ definite D (C.rowLift D V N x) d ⋏ reference D p d N ⋏
    imageChecks D V (inst1 C.motion.metric x) Y p d N h

theorem single_of_chart
    (e : Γ ⊢[PRAAx] D.action ≐ coordinateAction R (inst1 C.complement.fieldData z) J N
      (inst1 C.motion.dimension z) (inst1 C.complement.degree z))
    (check : let s := C.frameSize N x
             let M := inst1 C.motion.level x
             Γ ⊢[PRAAx] correctResidue V.matrix
               (readReduction D.decode D.context V.matrix D.columns M s N) M s)
    (ok : Γ ⊢[PRAAx] C.chartEntry D V R J N x z b j f) :
    Γ ⊢[PRAAx] C.singleData D (C.rowLift D V N x) J N x z b j f := by
  unfold chartEntry at ok
  ipra_rcases ok as ⟨row,coord,same,field,level,pos,ref,img⟩
  have eq := action_at_row e same field
  have scalars := OrbitMap.scalarData_of_coordinates eq coord
  exact .andI row (.andI scalars (.andI same
    (.andI (.andI img.andE₁.andE₁ img.andE₂.andE₁)
      (.andI level (.andI pos (.andI ref (admissible_of_image level ref check img)))))))

#print axioms single_of_chart

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
