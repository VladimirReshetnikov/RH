import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkFilter
import IPRADerivations.Foundations.BoundedRowFilter

/-! # Compile the three label tests independently of the old filter -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_nonzero_iff)
open LeanProofs.IPRA.Foundations.PackedRows (context)

open LeanProofs.IPRA.Foundations.BoundedSyntax (refineRows refineRows_iff onRows_refine onRows_refine_here)

/-- The chart and all of its inputs are programs of the common list
parameter. The representative has access to the term index as well. -/
def selectMarks (C : FrameLattices) (K : PTm 2) (g u m : PTm 1) (T : Chart 1)
    (U : Representative 2) (N n : PTm 1) :=
  refineRows K (C.candidateMark g u m T U N (var 0) n)

theorem selectMarks_iff (C : FrameLattices) (K : PTm 2) (g u m : PTm 1)
    (T : Chart 1) (U : Representative 2) (N n : PTm 1) (i x : PTm q) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (C.selectMarks K g u m T U N n) i x ≐ zero))
      (neg (inst2 K i x ≐ zero) ⋏
        (formula (C.candidateMark g u m T U N (var 0) n)).subst ![i,x]) :=
  refineRows_iff K _ i x

theorem markedRows_select {Ξ : List (Fm PTm 1)} (C : FrameLattices) (K : PTm 2)
    (g u m : PTm 1) (T : Chart 1) (U : Representative 2) (N n : PTm 1) :
    Ξ ⊢[PRAAx] C.markedRows g u m T U (C.selectMarks K g u m T U N n) N (var 0) n := by
  rw [markedRows_eq]
  exact onRows_refine_here K _ N

theorem markedRows_refine {A : BFm 2}
    (eq : (formula A).subst ![var 0,Syn.shift x] = formula (C.candidateMark g u m T U N x n)) :
    Γ ⊢[PRAAx] C.markedRows g u m T U (refineRows K A) N x n := by
  rw [markedRows_eq,← eq]
  exact onRows_refine K A N x

#print axioms selectMarks_iff
#print axioms markedRows_select

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
