import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetPair

/-! # Certify the two residue searches by the mark of each representative -/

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

variable {T : Chart q} {U : Representative (q+1)}

def cosetRows (C : FrameLattices) (P : CosetTable) (F : PTm 2) (ctx m : PTm q)
    (T : Chart q) (U : Representative (q+1)) (K : PTm 2) (N x n : PTm q) :=
  let D := overRow (C.keyedData T U K N x n)
  let L := C.keyedLift T U K N x n
  let z := Syn.shift T.address
  let h := inst1 C.complement.degree z
  let d := inst1 C.motion.dimension z
  let w := C.frameSize (Syn.shift n) z
  let M := inst1 C.motion.level z
  let G := sourceForm D L (C.liftScore T U n) (Syn.shift n*h) d
  onRows K N x (P.marked F G L.action U.matrix D.columns M w (Syn.shift n) h
    (Syn.shift ctx) (Syn.shift m))

theorem collisionLabels_of_cosetRows
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.cosetRows P F ctx m T U K N x n) :
    Γ ⊢[PRAAx] C.collisionLabels T U K N x b n j f := by
  unfold individualRows at localRows
  have entries : Γ ⊢[PRAAx] onRows K N x (C.keyedEntry T U K N x n b j f) :=
    .allI (.impI (.impI (step_of_all localRows).andE₁))
  have input := scoreInput_of_entry (step_of_all entries) (step_of_all (keyedRows_read entries))
  refine equalScores_of_marks (P := P) (F := F) (ctx := ctx) (m := m)
    (.allI (.impI (.impI input))) (.allI (.impI (.impI (.andI ?_ (step_of_all marks)))))
  simp only [liftScore,matrixScore,frameSize,Syn.shift,subst_inst1,PTm.subst_add,PTm.subst_mul]
  exact .eqRefl _

theorem keyed_of_cosetRows
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.cosetRows P F ctx m T U K N x n)
    (orders : Γ ⊢[PRAAx] C.orderedRows T U K N x b n j f) :
    Γ ⊢[PRAAx] C.keyedChecks T U K N x b n j f :=
  keyed_of_comparisons localRows (collisionLabels_of_cosetRows localRows marks) orders

#print axioms collisionLabels_of_cosetRows
#print axioms keyed_of_cosetRows

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
