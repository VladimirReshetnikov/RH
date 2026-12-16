import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameKeyedTests

/-! # Separate the geometric and representative obligations for a list of lifts -/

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

/-- The common chart and the local geometry, before minimization. -/
def individualRows (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  onRows K N x (C.keyedEntry T U K N x n b j f ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0))

/-- Only exact collisions with the prescribed moves compare the matrix labels. -/
def collisionLabels (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  onPairs K N x (equalScores (C.pairCollision K N x b n j f) (C.liftScore T U n))

def orderedRows (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  let D := C.keyedData T U K N x n
  let L := C.keyedLift T U K N x n
  let s := C.liftScore T U n
  rankedPairs (C.scoredBallot D L s K N x b n j f) K N x U.index

theorem keyed_of_comparisons
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (labels : Γ ⊢[PRAAx] C.collisionLabels T U K N x b n j f)
    (orders : Γ ⊢[PRAAx] C.orderedRows T U K N x b n j f) :
    Γ ⊢[PRAAx] C.keyedChecks T U K N x b n j f := by
  unfold orderedRows at orders
  have scores := (preferred_iff_equal (Γ := Γ) (C.pairCollision K N x b n j f)
    K N x (C.liftScore T U n)).iffMpr labels
  have other := step_of_all (chosen_of_ranked orders)
  have entry := step_of_all localRows
  exact .allI (.impI (.impI (.andI entry.andE₁ (.andI entry.andE₂ (.andI (step_of_all scores) other)))))

theorem keyed_iff_comparisons (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :
    Γ ⊢[PRAAx] Fm.iff (C.keyedChecks T U K N x b n j f)
      (C.individualRows T U K N x b n j f ⋏ C.collisionLabels T U K N x b n j f ⋏
        C.orderedRows T U K N x b n j f) := by
  refine .iffI (.impI ?_) (.impI (keyed_of_comparisons Prf.hyp0.andE₁
    Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))
  have ok : C.keyedChecks T U K N x b n j f :: Γ ⊢[PRAAx] C.keyedChecks T U K N x b n j f := Prf.hyp0
  unfold keyedChecks at ok
  have row := step_of_all ok
  refine .andI (.allI (.impI (.impI (.andI row.andE₁ row.andE₂.andE₁)))) (.andI ?_ ?_)
  · exact (preferred_iff_equal (C.pairCollision K N x b n j f) K N x (C.liftScore T U n)).iffMp
      (.allI (.impI (.impI row.andE₂.andE₂.andE₁)))
  · unfold orderedRows
    apply ranked_of_chosenRows
    exact .allI (.impI (.impI row.andE₂.andE₂.andE₂))

#print axioms keyed_iff_comparisons

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
