import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenStoredDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSameRows

/-! # Reduce the diagonal scan to its two original index estimates -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count subst_count)
open MomentParameters (rowValues)
open RationalCoupled (traceSimilarity)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload subst_payload)
open TraceDiagram (storeOrder DiagonalAttachments orderAt squareTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indexChecks (Z : TraceDiagram.MotionPair 2) (d : TraceDiagram 2) (b : Cut 2) (K : PTm 2)
    (J u q : PTm n) (s : DiagonalAttachments (n+1)) :=
  let p := (Z.graphProgram d).prepared b K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let w := var 0
    let v := Syn.shift u
    let r := (p.output false b K).read w v
    let l := (d.prepared b K).read w v
    let a := (Z.read w v).u*(two*r.f)
    s.first.check l.left.R a r.f (Syn.shift q) ⋏ s.second.check l.right.R a r.f (Syn.shift q))

theorem diagonal_of_terms (d : TraceDiagram 2) (c : Cut 2) (X F mask A R : PTm 2)
    (M B H m g t f y v cfg k level N E a C P x W Q D i prime : PTm n) (s : DiagonalAttachments (n+1))
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f (pairT P y) level N E a C)
    (pos : Γ ⊢[PRAAx] le one f ⋏ le one level ⋏ le one N)
    (ord : Γ ⊢[PRAAx] orderAt E a C f W Q D i)
    (sq : Γ ⊢[PRAAx] squareTrace E C f)
    (norm : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f)) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter false (labels c X A) (screened X F) mask
    let b := (computed c X).fixedIndex
    let d₀ := firstDiagram d c K X A
    let V := pair K X (correction K A)
    let Z := V.motions d₀.g
    let d₁ := (Z.withTests d₀ b K).limited b K Z.u
    let J := count K M B (payload H m z q v x₀)
    (Γ ⊢[PRAAx] indexChecks Z d₁ b K J u prime s) →
    (Γ ⊢[PRAAx] Z.sameRows (correction K A) d₁ b K J u prime W Q D i s) := by
  intro q z x₀ u K b d₀ V Z d₁ J costs
  apply labelled_diagonal d₁ c X F mask A M B H m g t f y v cfg k level N E a C P x prime W Q D i s
  refine .allI (.impI (.impI (.andI (Prf.wk ?_) (costs.allOpen.wk.impE Prf.hyp0).wk)))
  let bound := lt (var 0) (Syn.shift J)
  have hw : (bound :: Γ.map Fm.shift) ⊢[PRAAx] bound := Prf.hyp0
  have items := h.shift.wk (ψ := bound)
  have good := pos.shift.wk (ψ := bound)
  have order := ord.shift.wk (ψ := bound)
  have square := sq.shift.wk (ψ := bound)
  have sim := norm.shift.wk (ψ := bound)
  simp only [bound,J,x₀,z,q,Fm.shift,Fm.subst,Syn.shift,subst_terms,subst_params,subst_count,
    subst_payload,subst_source,TraceDiagram.subst_storeOrder,rowValues,subst_pairT,
    TraceDiagram.subst_orderAt,TraceDiagram.subst_squareTrace,RationalCoupled.subst_traceSimilarity,
    one,two,subst_le,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul] at hw items good order square sim ⊢
  exact stored_diagonal d c X F mask A R (var 0)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ items good order square sim hw

#print axioms diagonal_of_terms

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
