import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameKeyedSelection
import IPRADerivations.Foundations.BoundedScoreEquality

/-! # Certify the class and term searches by the four representative comparisons -/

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
variable {T : Chart q} {U : Representative (q+1)} {Δ : List (Fm PTm (q+1))}

open LeanProofs.IPRA.Foundations.PackedRows (rowDecoder context)

open LeanProofs.IPRA.Foundations.BoundedSyntax (preferred preferred_iff_equal onPairs
  equalScores scoreBounds preferred_of_pairs pairs_of_preferred onPairs_map)

variable {A : Ballot (q+2)} {idx : PTm (q+1)}

def rankedPairs (A : Ballot (q+2)) (K : PTm 2) (N x : PTm q) (idx : PTm (q+1)) :=
  onPairs K N x (A.ranked (Syn.shift idx) (Syn.subst holdSecond idx) (var 1) (var 0))

theorem chosen_of_ranked (ok : Γ ⊢[PRAAx] rankedPairs A K N x idx) :
    Γ ⊢[PRAAx] onRows K N x (A.chosen K N x idx) := by
  unfold rankedPairs at ok
  have classes := onPairs_map (Q := scoreBounds A.leftClass A.rightClass idx) ok
    (fun h => .andI h.andE₁ h.andE₂.andE₁)
  have terms := onPairs_map (Q := scoreBounds A.leftTerm A.rightTerm (var 0)) ok
    (fun h => h.andE₂.andE₂)
  have c := step_of_all (preferred_of_pairs classes)
  have t := step_of_all (preferred_of_pairs terms)
  exact .allI (.impI (.impI (.andI c t)))

theorem ranked_of_chosenRows (ok : Γ ⊢[PRAAx] onRows K N x (A.chosen K N x idx)) :
    Γ ⊢[PRAAx] rankedPairs A K N x idx := by
  have row := step_of_all ok
  have c : Γ ⊢[PRAAx] onRows K N x (preferred A.leftClass A.rightClass K N x idx) :=
    .allI (.impI (.impI row.andE₁))
  have t : Γ ⊢[PRAAx] onRows K N x (preferred A.leftTerm A.rightTerm K N x (var 0)) :=
    .allI (.impI (.impI row.andE₂))
  have classes := step_of_all (step_of_all (pairs_of_preferred c))
  have terms := step_of_all (step_of_all (pairs_of_preferred t))
  exact .allI (.impI (.impI (.allI (.impI (.impI (.andI classes.andE₁ (.andI classes.andE₂ terms)))))))

theorem chosen_iff_ranked (A : Ballot (q+2)) (K : PTm 2) (N x : PTm q) (idx : PTm (q+1)) :
    Γ ⊢[PRAAx] Fm.iff (onRows K N x (A.chosen K N x idx)) (rankedPairs A K N x idx) :=
  .iffI (.impI (ranked_of_chosenRows .hyp0)) (.impI (chosen_of_ranked .hyp0))

#print axioms chosen_iff_ranked

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
