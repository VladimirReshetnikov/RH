import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetSources
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetCollision

/-! # Read a labelled source type at the common frame address -/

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

variable {y s t ctx m : PTm q} {P : CosetTable}

open RationalLatticeBox (rectKey subst_rectKey)
variable {F : PTm 2}

def markedSource (C : FrameLattices) (P : CosetTable) (F : PTm 2)
    (D : Data q) (X : Lift q) (s N z ctx m : PTm q) :=
  let h := inst1 C.complement.degree z
  let d := inst1 C.motion.dimension z
  let w := C.frameSize N z
  let M := inst1 C.motion.level z
  s ≐ rectKey X.matrix w w M ⋏
    P.marked F (sourceForm D X s (N*h) d) X.action X.matrix D.columns M w N h ctx m

theorem subst_markedSource {l : ℕ} (σ : Fin q → PTm l) (C : FrameLattices)
    (P : CosetTable) (F : PTm 2) (D : Data q) (X : Lift q) (s N z ctx m : PTm q) :
    (C.markedSource P F D X s N z ctx m).subst σ =
      C.markedSource P F (D.reindex σ) (X.reindex σ) (Syn.subst σ s) (Syn.subst σ N)
        (Syn.subst σ z) (Syn.subst σ ctx) (Syn.subst σ m) := by
  simp only [markedSource,frameSize,sourceForm,formAt,atScore,Fm.subst_and,Fm.subst_eq,
    subst_rectKey,CosetTable.subst_marked,subst_metric,subst_inst2,subst_inst1,subst_pairT,
    PTm.subst_add,PTm.subst_mul,Data.reindex,Lift.reindex]

theorem marked_at_source (same : Γ ⊢[PRAAx] OrbitMap.shared C.motion C.complement x z)
    (ok : Γ ⊢[PRAAx] C.markedSource P F D X s N z ctx m) :
    Γ ⊢[PRAAx] C.markedSource P F D X s N x ctx m := by
  dsimp only [markedSource,frameSize,sourceForm] at ok
  ipra_rw [same.andE₁,same.andE₂.andE₁,same.andE₂.andE₂.andE₂.andE₁] at ok
    using [CosetTable.subst_marked,subst_metric,subst_rectKey]
  exact ok

#print axioms marked_at_source

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
