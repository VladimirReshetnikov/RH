import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResiduePair

/-! # Recover the list comparisons by two residue searches and the class and term minima -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula onRows_square)
variable {L : Lift (q+1)} {s : PTm (q+1)} {Δ : List (Fm PTm (q+2))}

def scoredChecks (C : FrameLattices) (D : Data q) (L : Lift (q+1)) (s : PTm (q+1))
    (J z : PTm q) (K : PTm 2) (N x b n j f : PTm q) :=
  onRows K N x (C.scoreInput D L s J n x z b j f ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    C.scoreCheck K N x b n j f s ⋏
    (C.scoredBallot D L s K N x b n j f).chosen K N x L.index)

theorem checks_of_scored (ok : Γ ⊢[PRAAx] C.scoredChecks D L s J z K N x b n j f) :
    Γ ⊢[PRAAx] C.checks K N x b n j f := by
  unfold scoredChecks at ok
  let S := formula (C.pairCollision K N x b n j f) ⟶ var 1 ≐ var 0
  have checked := onRows_square (S := S) ok (by
    intro Θ hi hj ki kj left right
    have eq := scores_of_collision hi hj ki kj left.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₁
    have rank := Ballot.ranked_of_chosen hi hj ki kj left.andE₂.andE₂.andE₂ right.andE₂.andE₂.andE₂
    exact separate_scored left.andE₁ right.andE₁ eq rank)
  have row := step_of_all checked
  exact .allI (.impI (.impI (.andI row.andE₁.andE₁.andE₁ (.andI row.andE₁.andE₂.andE₁ row.andE₂))))

#print axioms checks_of_scored

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
