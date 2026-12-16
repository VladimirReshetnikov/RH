import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenClasses
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLocalMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceVariables

/-! # Conditions on an individual lift referred to one common frame -/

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

def singleLift (C : FrameLattices) (D : Data q) (X : Lift q) (N x z : PTm q) :=
  let h := inst1 C.complement.degree x
  let p := N*h
  let d := inst1 C.motion.dimension x
  let M := inst1 C.motion.level x
  OrbitMap.shared C.motion C.complement x z ⋏
    OrbitMap.source C.motion C.complement N x X.matrix D.columns ⋏
    lt two M ⋏ definite D X d ⋏ reference D p d N ⋏
    admissible D X (inst1 C.motion.metric x) M p d N h

theorem subst_singleLift {l : ℕ} (σ : Fin q → PTm l) (C : FrameLattices)
    (D : Data q) (X : Lift q) (N x z : PTm q) :
    (C.singleLift D X N x z).subst σ =
      C.singleLift (D.reindex σ) (X.reindex σ) (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ z) := by
  simp only [singleLift,Fm.subst_and,OrbitMap.subst_shared,OrbitMap.subst_source,subst_lt,
    FrameChoice.subst_definite,FrameChoice.subst_reference,FrameChoice.subst_admissible,
    subst_inst1,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
  rfl

def singleData (C : FrameLattices) (D : Data q) (X : Lift q) (J N x z b j f : PTm q) :=
  C.ready x b N j f ⋏
    OrbitMap.scalarData D.action J C.closing C.motion C.lift C.padding C.complement N x ⋏
    C.singleLift D X N x z

theorem subst_singleData {l : ℕ} (σ : Fin q → PTm l) (C : FrameLattices)
    (D : Data q) (X : Lift q) (J N x z b j f : PTm q) :
    (C.singleData D X J N x z b j f).subst σ =
      C.singleData (D.reindex σ) (X.reindex σ) (Syn.subst σ J) (Syn.subst σ N)
        (Syn.subst σ x) (Syn.subst σ z) (Syn.subst σ b) (Syn.subst σ j) (Syn.subst σ f) := by
  simp only [singleData,Fm.subst_and,subst_ready,OrbitMap.subst_scalarData,subst_singleLift]
  rfl

#print axioms subst_singleData

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
