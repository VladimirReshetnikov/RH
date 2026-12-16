import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMatch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameKeyedList

/-! # Read the two source forms before comparing their residue contexts -/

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

open FrameChoice (formAt)
open OrbitMap (collision normal full)

variable {y s t ctx m : PTm q} {P : CosetTable}

def sourceForm (D : Data q) (X : Lift q) (s p d : PTm q) :=
  metric (formAt (atScore D s) X) p d

theorem basis_of_admissible {M p d h : PTm q}
    (a : Γ ⊢[PRAAx] admissible (atScore D s) X G M p d N h) :
    Γ ⊢[PRAAx] basisLift (metric G p d) (sourceForm D X s p d) X.matrix (p+(d+p)) := by
  have lift := a.andE₁
  unfold matrixLift at lift
  ipra_rcases lift as ⟨nz,i,inv,_,_,gram⟩
  exact .andI nz (.andI i (.andI inv gram))

def sourceChange (C : FrameLattices) (D : Data q) (X Y : Lift q) (s t N x y a c : PTm q) :=
  let U := full C.closing C.motion C.lift C.padding C.complement C.isotropic N x y a c
  let V := normal C.motion C.lift C.padding C.complement N y a c
  let h := inst1 C.complement.degree x
  let p := N*h
  let d := inst1 C.motion.dimension x
  let w := p+(d+p)
  let W := metric (inst1 C.motion.metric x) p d
  let G := sourceForm D X s p d
  let H := sourceForm D Y t p d
  let M := inst1 C.motion.level x
  le one M ⋏ basisLift W G X.matrix w ⋏ basisLift W H Y.matrix w ⋏
    residueEquiv G H X.action Y.action X.matrix Y.matrix
      (rightFactor U.matrix V.matrix X.matrix Y.matrix w)
      (rightFactor V.matrix U.matrix Y.matrix X.matrix w) D.columns M w N h

#print axioms basis_of_admissible

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
