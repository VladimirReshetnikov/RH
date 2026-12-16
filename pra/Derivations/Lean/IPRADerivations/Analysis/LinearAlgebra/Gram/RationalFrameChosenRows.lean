import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonGeometry

/-! # Derive all comparison tests from one check on each retained row -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows onRows_square)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)
variable {L : Lift (q+1)}

def minimumChecks (C : FrameLattices) (D : Data q) (L : Lift (q+1))
    (J z : PTm q) (K : PTm 2) (N x b n j f : PTm q) :=
  onRows K N x (C.rowInput D L J n x z b j f ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    (C.pairBallot (overPair D) L K N x b n j f).chosen K N x L.index)

theorem selected_of_minimum
    (ok : Γ ⊢[PRAAx] C.minimumChecks D L J z K N x b n j f) :
    Γ ⊢[PRAAx] C.selectedChecks (overPair D) (leftLift L) (rightLift L) K N x b n j f := by
  let up := fun t : PTm q => Syn.shift (Syn.shift t)
  let S := C.atPair K (up N) (up x) (up b) (up n) (up j) (up f)
    (fun r u v a c => comparison (overPair D) (leftLift L) (rightLift L)
      C.closing C.motion C.lift C.padding C.complement C.isotropic r u v a c (var 1) (var 0))
    (var 1) (var 0)
  unfold minimumChecks at ok
  have checked := onRows_square (S := S) ok (by
      intro Δ hi hj ki kj left right
      have rank := Ballot.ranked_of_chosen hi hj ki kj left.andE₂.andE₂ right.andE₂.andE₂
      exact FrameChoice.comparison_of_ranked
        (geometry_of_single _ _ (rowInput_left left.andE₁) (rowInput_right right.andE₁)) rank)
  have row := step_of_all checked
  exact .allI (.impI (.impI (.andI row.andE₁.andE₁.andE₁ (.andI row.andE₁.andE₂.andE₁ row.andE₂))))

def minimumTests (C : FrameLattices) (D : Data q) (L : Lift (q+1)) (J z : PTm q)
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.minimumChecks D L J z K N x b n j f

theorem tests_of_minimum
    (ok : Γ ⊢[PRAAx] C.minimumTests D L J z K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f :=
  tests_of_selected (D := overPair D) (X := leftLift L) (Y := rightLift L)
    (.andI ok.andE₁ (.andI ok.andE₂.andE₁ (selected_of_minimum ok.andE₂.andE₂)))

#print axioms selected_of_minimum
#print axioms tests_of_minimum

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
