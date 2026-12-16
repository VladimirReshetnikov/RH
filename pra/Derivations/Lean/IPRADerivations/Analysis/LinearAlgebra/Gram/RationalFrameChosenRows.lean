import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenClasses

/-! # Recover the nested comparison tests from a single row check -/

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

def rowData (C : FrameLattices) (K : PTm 2) (N x b n j f i : PTm q) :=
  C.ready (pairT i x) b n j f ⋏ C.coordinatesAt K N x b n j f i

def minimumChecks (C : FrameLattices) (D : Data (q+2)) (L : Lift (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  onRows K N x ((C.pairBallot D L K N x b n j f).chosen K N x L.index) ⋏
  onRows K N x (C.rowData K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
    (Syn.shift j) (Syn.shift f) (var 0) ⋏
    onRows K (Syn.shift N) (Syn.shift x) (C.pairData D L K N x b n j f))

theorem selected_of_minimum {D : Data (q+2)} {L : Lift (q+1)}
    (ok : Γ ⊢[PRAAx] C.minimumChecks D L K N x b n j f) :
    Γ ⊢[PRAAx] C.selectedChecks D (leftLift L) (rightLift L) K N x b n j f := by
  let up := fun z : PTm q => Syn.shift (Syn.shift z)
  let S := C.atPair K (up N) (up x) (up b) (up n) (up j) (up f)
    (fun r u v a c => comparison D (leftLift L) (rightLift L)
      C.closing C.motion C.lift C.padding C.complement C.isotropic r u v a c (var 1) (var 0))
    (var 1) (var 0)
  unfold minimumChecks at ok
  have checked := onRows_compare (S := S) ok.andE₁ ok.andE₂ (by
    intro Δ hi hj ki kj left right data
    have rank := Ballot.ranked_of_chosen hi hj ki kj left right
    exact FrameChoice.comparison_of_ranked data rank)
  have row := step_of_all checked
  exact .allI (.impI (.impI (.andI row.andE₁.andE₁ (.andI row.andE₁.andE₂ row.andE₂))))

def minimumTests (C : FrameLattices) (D : Data (q+2)) (L : Lift (q+1))
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.minimumChecks D L K N x b n j f

theorem tests_of_minimum {D : Data (q+2)} {L : Lift (q+1)}
    (ok : Γ ⊢[PRAAx] C.minimumTests D L K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f :=
  tests_of_selected (D := D) (X := leftLift L) (Y := rightLift L)
    (.andI ok.andE₁ (.andI ok.andE₂.andE₁ (selected_of_minimum ok.andE₂.andE₂)))

#print axioms selected_of_minimum
#print axioms tests_of_minimum

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
