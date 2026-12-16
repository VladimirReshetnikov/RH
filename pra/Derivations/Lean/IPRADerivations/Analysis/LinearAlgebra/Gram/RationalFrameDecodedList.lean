import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedChoice

/-! # Decode the row using the integral representative of its column residue -/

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

/-- Each matrix agrees modulo the level with the selected matrix for its
column key. Distinct integral matrices in the same residue class are allowed. -/
def residueMatch (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2)
    (N x n : PTm q) :=
  let y := pairT (var 0) (Syn.shift x)
  let s := C.frameSize (Syn.shift n) y
  let M := inst1 C.motion.level y
  let A := matchedMatrix K N x (C.imageKey T U n x) U.matrix
  rectKey U.matrix s s M ≐ rectKey A s s M

theorem row_of_chart (ok : Δ ⊢[PRAAx] C.chartInput T U K N x n b j f)
    (matchKey : Δ ⊢[PRAAx] C.residueMatch T U K N x n)
    (iy : Δ ⊢[PRAAx] integerMatrix (matchedMatrix K N x (C.imageKey T U n x) U.matrix)
      (Syn.shift (C.frameSize n T.address))) :
    Δ ⊢[PRAAx] C.rowInput (C.commonData T U K N x n) (C.chartLift T U K N x n)
      T.conjugation n x T.address b j f := by
  have size := chartSize ok
  ipra_rw [size] at iy using [subst_integerMatrix]
  unfold chartInput at ok
  refine single_of_chart ?_ ?_ ok
  · rw [common_action]
    exact .eqRefl _
  · let y := pairT (var 0) (Syn.shift x)
    exact correct_of_rows (K := K) (N := N) (x := x) (A := U.matrix) (B := Syn.shift T.columns)
      (L := inst1 C.motion.level y) (s := C.frameSize (Syn.shift n) y) (d := Syn.shift n)
      iy matchKey

#print axioms row_of_chart

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
