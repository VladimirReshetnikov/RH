import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkReference

/-! # Supply the coset data from three numerical tests on each retained lift -/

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

def markedRows (C : FrameLattices) (g u m : PTm q) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x n : PTm q) :=
  let D := overRow (C.keyedData T U K N x n)
  let L := C.keyedLift T U K N x n
  let z := Syn.shift T.address
  let h := inst1 C.complement.degree z
  let d := inst1 C.motion.dimension z
  let w := C.frameSize (Syn.shift n) z
  let M := inst1 C.motion.level z
  let G := sourceForm D L (C.liftScore T U n) (Syn.shift n*h) d
  onRows K N x (hasMark (Syn.shift g) (Syn.shift u) G L.action U.matrix (Syn.shift T.columns)
    M w (Syn.shift n) h (Syn.shift m))

def markedContext (C : FrameLattices) (T : Chart q) (g u n : PTm q) :=
  markContext g u T.columns (inst1 C.motion.level T.address) (C.frameSize n T.address)
    n (inst1 C.complement.degree T.address)

theorem cosetRows_of_marks
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n) :
    Γ ⊢[PRAAx] C.cosetRows frameTable typeProgram (C.markedContext T g u n) m T U K N x n := by
  have e := entry_reference (step_of_all localRows).andE₁
  have ok := marked_of_codes e.andE₁ e.andE₂ (step_of_all marks)
  refine .allI (.impI (.impI ?_))
  simp only [markedContext,Syn.shift,subst_markContext,frameSize,subst_inst1,
    PTm.subst_add,PTm.subst_mul]
  exact ok

#print axioms cosetRows_of_marks

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
