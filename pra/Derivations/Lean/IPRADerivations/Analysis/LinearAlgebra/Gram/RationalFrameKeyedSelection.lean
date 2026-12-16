import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameKeyedLift

/-! # Local residue checks for the two finite frame counts -/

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

/-- The first pair of searches compares full matrix residues only on exact
frame collisions. The other two pairs compare marked classes and terms. -/
def keyedChecks (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  let D := C.keyedData T U K N x n
  let L := C.keyedLift T U K N x n
  let s := C.liftScore T U n
  onRows K N x (C.keyedEntry T U K N x n b j f ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    C.scoreCheck K N x b n j f s ⋏
    (C.scoredBallot D L s K N x b n j f).chosen K N x U.index)

theorem scored_of_keyed (ok : Γ ⊢[PRAAx] C.keyedChecks T U K N x b n j f) :
    Γ ⊢[PRAAx] C.scoredChecks (C.keyedData T U K N x n) (C.keyedLift T U K N x n)
      (C.liftScore T U n) T.conjugation T.address K N x b n j f := by
  unfold keyedChecks at ok
  have row := step_of_all ok
  have entries : Γ ⊢[PRAAx] onRows K N x (C.keyedEntry T U K N x n b j f) :=
    .allI (.impI (.impI row.andE₁))
  have red := step_of_all (keyedRows_read entries)
  exact .allI (.impI (.impI (.andI (scoreInput_of_entry row.andE₁ red) row.andE₂)))

def keyedTests (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.keyedChecks T U K N x b n j f

theorem tests_of_keyed (ok : Γ ⊢[PRAAx] C.keyedTests T U K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f :=
  .andI ok.andE₁ (.andI ok.andE₂.andE₁ (checks_of_scored (scored_of_keyed ok.andE₂.andE₂)))

#print axioms scored_of_keyed
#print axioms tests_of_keyed

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
