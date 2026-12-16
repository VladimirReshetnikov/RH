import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkRows

/-! # Replace collision comparisons by three computed labels for each retained row -/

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

open RationalIntegralBlocks (integerRect subst_integerRect)
variable {g u m : PTm q}

theorem collisionLabels_of_marks
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n) :
    Γ ⊢[PRAAx] C.collisionLabels T U K N x b n j f :=
  collisionLabels_of_cosetRows localRows (cosetRows_of_marks localRows marks)

theorem keyed_of_marks
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n)
    (orders : Γ ⊢[PRAAx] C.orderedRows T U K N x b n j f) :
    Γ ⊢[PRAAx] C.keyedChecks T U K N x b n j f :=
  keyed_of_comparisons localRows (collisionLabels_of_marks localRows marks) orders

#print axioms collisionLabels_of_marks
#print axioms keyed_of_marks

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
