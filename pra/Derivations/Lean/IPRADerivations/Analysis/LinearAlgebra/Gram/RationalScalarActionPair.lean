import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedList
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenRows

/-! # Recover the common decoder from the retained representatives -/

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

def chartChecks (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  let D := C.commonData T U K N x n
  let L := C.chartLift T U K N x n
  onRows K N x (C.chartInput T U K N x n b j f ⋏ C.residueMatch T U K N x n ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    (C.pairBallot (overPair D) L K N x b n j f).chosen K N x U.index)

theorem minimum_of_chart (ok : Γ ⊢[PRAAx] C.chartChecks T U K N x b n j f) :
    Γ ⊢[PRAAx] C.minimumChecks (C.commonData T U K N x n) (C.chartLift T U K N x n)
      T.conjugation T.address K N x b n j f := by
  unfold chartChecks at ok
  have row := step_of_all ok
  have integral : Γ ⊢[PRAAx] onRows K N x (integerMatrix U.matrix (Syn.shift (C.frameSize n T.address))) :=
    .allI (.impI (.impI (chart_integer row.andE₁)))
  have other := step_of_all (matched_integer (C.imageKey T U n x) integral)
  exact .allI (.impI (.impI (.andI (row_of_chart row.andE₁ row.andE₂.andE₁ other) row.andE₂.andE₂)))

def chartTests (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.chartChecks T U K N x b n j f

theorem tests_of_chart (ok : Γ ⊢[PRAAx] C.chartTests T U K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f :=
  tests_of_minimum (D := C.commonData T U K N x n) (L := C.chartLift T U K N x n)
    (J := T.conjugation) (z := T.address)
    (.andI ok.andE₁ (.andI ok.andE₂.andE₁ (minimum_of_chart ok.andE₂.andE₂)))

#print axioms minimum_of_chart
#print axioms tests_of_chart

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
