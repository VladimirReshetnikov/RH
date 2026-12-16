import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueScores

/-! # Transport the data of a frame along equality of its residue label -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula onRows_square)
variable {L : Lift (q+1)} {s : PTm (q+1)} {Δ : List (Fm PTm (q+2))}

def atScore (D : Data q) (s : PTm q) : Data q :=
  {D with context := pairT D.context s}

def scoreData (C : FrameLattices) (D : Data q) (X : Lift q) (s J N x z b j f : PTm q) :=
  C.singleData (atScore D s) X J N x z b j f

theorem subst_scoreData {l : ℕ} (σ : Fin q → PTm l) (C : FrameLattices)
    (D : Data q) (X : Lift q) (s J N x z b j f : PTm q) :
    (C.scoreData D X s J N x z b j f).subst σ =
      C.scoreData (D.reindex σ) (X.reindex σ) (Syn.subst σ s) (Syn.subst σ J)
        (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ z) (Syn.subst σ b)
        (Syn.subst σ j) (Syn.subst σ f) := by
  simp only [scoreData,subst_singleData,atScore,Data.reindex,subst_pairT]

theorem scoreData_change {s t : PTm q} (e : Γ ⊢[PRAAx] s ≐ t)
    (ok : Γ ⊢[PRAAx] C.scoreData D X s J N x z b j f) :
    Γ ⊢[PRAAx] C.scoreData D X t J N x z b j f := by
  let P := C.scoreData (overRow D) (X.reindex (fun i => var i.succ)) (var 0) (Syn.shift J)
    (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift b) (Syn.shift j) (Syn.shift f)
  have sub (w : PTm q) : P.subst (Syn.inst w) = C.scoreData D X w J N x z b j f := by
    simp only [P,subst_scoreData,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,overRow,
      Data.reindex,Lift.reindex,Syn.subst_subst,Syn.inst_succ,Syn.subst_id]
  rw [← sub s] at ok
  rw [← sub t]
  exact Prf.eqSubst1 P e ok

#print axioms scoreData_change

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
