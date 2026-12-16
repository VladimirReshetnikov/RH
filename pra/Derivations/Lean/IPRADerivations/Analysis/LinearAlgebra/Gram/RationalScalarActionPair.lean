import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarActionLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenRows

/-! # Use the same chart for all retained rows of a list -/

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

variable {T : Chart q} {U : Representative (q+1)} {Δ : List (Fm PTm (q+1))}

def chartLift (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (n x : PTm q) :=
  C.rowLift (overRow (C.commonData T n)) U (Syn.shift n) (pairT (var 0) (Syn.shift x))

def chartInput (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (n x b j f : PTm q) :=
  C.chartEntry (overRow (C.commonData T n)) U (rowCoordinates T.coords)
    (Syn.shift T.conjugation) (Syn.shift n) (pairT (var 0) (Syn.shift x))
    (Syn.shift T.address) (Syn.shift b) (Syn.shift j) (Syn.shift f)

theorem row_of_chart (ok : Δ ⊢[PRAAx] C.chartInput T U n x b j f) :
    Δ ⊢[PRAAx] C.rowInput (C.commonData T n) (C.chartLift T U n x)
      T.conjugation n x T.address b j f := by
  unfold chartInput at ok
  refine single_of_chart ?_ ok
  rw [common_action]
  exact .eqRefl _

def chartChecks (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  let D := C.commonData T n
  let L := C.chartLift T U n x
  onRows K N x (C.chartInput T U n x b j f ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    (C.pairBallot (overPair D) L K N x b n j f).chosen K N x U.index)

theorem minimum_of_chart (ok : Γ ⊢[PRAAx] C.chartChecks T U K N x b n j f) :
    Γ ⊢[PRAAx] C.minimumChecks (C.commonData T n) (C.chartLift T U n x)
      T.conjugation T.address K N x b n j f := by
  unfold chartChecks at ok
  have row := step_of_all ok
  exact .allI (.impI (.impI (.andI (row_of_chart row.andE₁) row.andE₂)))

def chartTests (C : FrameLattices) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.chartChecks T U K N x b n j f

theorem tests_of_chart (ok : Γ ⊢[PRAAx] C.chartTests T U K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f :=
  tests_of_minimum (D := C.commonData T n) (L := C.chartLift T U n x)
    (J := T.conjugation) (z := T.address)
    (.andI ok.andE₁ (.andI ok.andE₂.andE₁ (minimum_of_chart ok.andE₂.andE₂)))

#print axioms row_of_chart
#print axioms tests_of_chart

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
