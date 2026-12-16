import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetType

/-! # Deduce equality of the two scores from marks on the individual lifts -/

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

open RationalLatticeBox (rectKey subst_rectKey)
variable {F : PTm 2}

theorem scores_of_marks
    (l : Γ ⊢[PRAAx] C.scoreData D X s J N x z b j f)
    (r : Γ ⊢[PRAAx] C.scoreData D Y t J N y z b j f)
    (lx : Γ ⊢[PRAAx] C.markedSource P F D X s N z ctx m)
    (ly : Γ ⊢[PRAAx] C.markedSource P F D Y t N z ctx m)
    (e : Γ ⊢[PRAAx] collision C.closing C.motion C.lift C.padding C.complement C.isotropic N x y a c) :
    Γ ⊢[PRAAx] s ≐ t := by
  have sx := l.andE₂.andE₂.andE₁
  have left := marked_at_source sx lx
  have right := marked_at_source sx ly
  have iso := change_of_collision l r e
  unfold sourceChange at iso
  ipra_rcases iso as ⟨hm,x,y,change⟩
  have key := CosetTable.marked_eq hm x y left.andE₂ right.andE₂ change
  exact left.andE₁.eqTrans (key.eqTrans right.andE₁.eqSymm)

#print axioms scores_of_marks

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
