import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetIdentification

/-! # Check each retained row in its own coset before comparing two lifts -/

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

def markedInput (C : FrameLattices) (P : CosetTable) (F : PTm 2)
    (D : Data q) (L : Lift (q+1)) (s : PTm (q+1)) (N z ctx m : PTm q) :=
  C.markedSource P F (overRow D) L s (Syn.shift N) (Syn.shift z) (Syn.shift ctx) (Syn.shift m)

theorem scoreInput_other
    (ok : Θ ⊢[PRAAx] (C.scoreInput D L s J N x z b j f).subst holdSecond) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Θ ⊢[PRAAx] C.scoreData (overPair D) (rightLift L) (Syn.subst holdSecond s)
      (up J) (up N) (pairT (var 0) (up x)) (up z) (up b) (up j) (up f) := by
  unfold scoreInput at ok
  rw [subst_scoreData,overRow_hold] at ok
  simp only [subst_pairT,holdSecond,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] at ok
  exact ok

theorem marks_left (l : Θ ⊢[PRAAx] Fm.shift (C.markedInput P F D L s N z ctx m)) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Θ ⊢[PRAAx] C.markedSource P F (overPair D) (leftLift L) (Syn.shift s)
      (up N) (up z) (up ctx) (up m) := by
  simp only [Fm.shift,markedInput,subst_markedSource] at l
  exact l

theorem marks_right (r : Θ ⊢[PRAAx] (C.markedInput P F D L s N z ctx m).subst holdSecond) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Θ ⊢[PRAAx] C.markedSource P F (overPair D) (rightLift L) (Syn.subst holdSecond s)
      (up N) (up z) (up ctx) (up m) := by
  unfold markedInput at r
  rw [subst_markedSource,overRow_hold] at r
  simp only [holdSecond,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] at r
  exact r

#print axioms scoreInput_other
#print axioms marks_right

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
