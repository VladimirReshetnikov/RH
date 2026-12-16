import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetRows

/-! # Discharge every exact collision using a common coset position -/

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

variable {y t ctx m : PTm q} {P : CosetTable}

open RationalLatticeBox (rectKey subst_rectKey)
variable {F : PTm 2}

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula onRows_pair onPairs equalScores)
variable {L : Lift (q+1)} {s : PTm (q+1)} {Θ : List (Fm PTm (q+2))}

theorem scores_from_inputs
    (l : Θ ⊢[PRAAx] Fm.shift (C.scoreInput D L s J n x z b j f))
    (r : Θ ⊢[PRAAx] (C.scoreInput D L s J n x z b j f).subst holdSecond)
    (lx : Θ ⊢[PRAAx] Fm.shift (C.markedInput P F D L s n z ctx m))
    (ly : Θ ⊢[PRAAx] (C.markedInput P F D L s n z ctx m).subst holdSecond) :
    Θ ⊢[PRAAx] equalScores (C.pairCollision K N x b n j f) s := by
  let up := fun t : PTm q => Syn.shift (Syn.shift t)
  let a := pairT (C.words.anchor K (up N) (up x) (up b) (up n) (up j) (up f) (var 1)) (up x)
  let c := pairT (C.words.secondAnchor K (up N) (up x) (up b) (up n) (up j) (up f) (var 1)) (up x)
  exact .impI (scores_of_marks (a := a) (c := c) (scoreInput_left l.wk) (scoreInput_other r.wk)
    (marks_left lx.wk) (marks_right ly.wk) .hyp0)

theorem equalScores_of_marks
    (inputs : Γ ⊢[PRAAx] onRows K N x (C.scoreInput D L s J n x z b j f))
    (labels : Γ ⊢[PRAAx] onRows K N x (C.markedInput P F D L s n z ctx m)) :
    Γ ⊢[PRAAx] onPairs K N x (equalScores (C.pairCollision K N x b n j f) s) := by
  have rows := step_of_all (step_of_all (onRows_pair inputs))
  have pair := step_of_all (step_of_all (onRows_pair labels))
  exact .allI (.impI (.impI (.allI (.impI (.impI
    (scores_from_inputs rows.andE₁ rows.andE₂ pair.andE₁ pair.andE₂))))))

#print axioms equalScores_of_marks

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
