import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProjectionIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenIndexRows

/-! # Check the indices on the two uncorrected motion matrices

The projections read the dimension and modulus from the scan.
The action key and the graph lifts are absent from both tests. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count subst_count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload subst_payload)
open TraceDiagram (storeOrder DiagonalAttachments MotionPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projected (Z : MotionPair 2) (g : PTm 2) (J u q : PTm n) (s : DiagonalAttachments (n+1)) :=
  let shared := MomentParameters.shared
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let w := var 0
    let v := Syn.shift u
    let f := inst2 (sndT (fstT shared)) w v
    let N := inst2 (sndT (sndT shared)) w v
    let z := Z.read w v
    let d := z.u*(two*f)
    let test := fun X => projectionRows X N (inst2 g w v) z.blocks (two*f) d
    s.first.check (test z.X) d f (Syn.shift q) ⋏ s.second.check (test z.Y) d f (Syn.shift q))

private theorem positive_at_params (p : TraceDiagram 2) (b : Cut 2) (K : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C x : PTm n)
    (pos : Γ ⊢[PRAAx] le one f ⋏ le one level ⋏ le one N) :
    let u := params M B H m z g t f y v cfg k level N E a C x
    Γ ⊢[PRAAx] TraceProgram.positive ((p.output false b K).read w u) :=
  read_positive p false b K w M B H m z (source N m g t f E C y) v cfg k f level N
    (storeOrder E a C x) pos

theorem indices_of_projected (d : TraceDiagram 2) (c : Cut 2) (X F mask A R : PTm 2)
    (M B H m g t f y v cfg k level N E a C P x prime : PTm n) (s : DiagonalAttachments (n+1))
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f (pairT P y) level N E a C)
    (pos : Γ ⊢[PRAAx] le one f ⋏ le one level ⋏ le one N) :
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
    (Γ ⊢[PRAAx] projected Z d₀.g J u prime s) →
    (Γ ⊢[PRAAx] indexChecks Z d₁ b K J u prime s) := by
  intro q z x₀ u K b d₀ V Z d₁ J checks
  let p := (Z.graphProgram d₁).prepared b K
  let w := (var 0 : PTm (n+1))
  let v₀ := Syn.shift u
  let r := (p.output false b K).read w v₀
  let l := (d₁.prepared b K).read w v₀
  let bound := lt w (Syn.shift J)
  let ctx := bound :: Γ.map Fm.shift
  have hw : ctx ⊢[PRAAx] bound := Prf.hyp0
  have items := h.shift.wk (ψ := bound)
  have good := pos.shift.wk (ψ := bound)
  have data : ctx ⊢[PRAAx] (Z.read w v₀).sourceGeometry l r (inst2 (correction K A) w v₀) ⋏
      TraceProgram.positive r := by
    simp only [ctx,bound,J,x₀,r,l,v₀,u,z,q,Fm.shift,Fm.subst,Syn.shift,subst_terms,subst_params,subst_count,
      subst_payload,subst_source,TraceDiagram.subst_storeOrder,rowValues,subst_pairT,
      one,subst_le,PTm.subst_succ,PTm.subst_zero] at hw items good ⊢
    exact .andI (retained_source false d₁ p b (labels c X A) X F mask A R w
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ items hw)
      (positive_at_params p b K w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ good)
  refine .allI (.impI ?_)
  exact MotionPair.projection_indices (a := s.first) (b := s.second) (q := Syn.shift prime)
    (z := Z.read w v₀) (l := l) (r := r)
    (V.read_chart false d₀ p b K w v₀) (V.read_transport false d₀ p b K w v₀)
    (V.read_size d₀ w v₀) (Z.read_tests false d₀ p b K w v₀)
    data.andE₁.andE₁ data.andE₂.andE₂.andE₂ (checks.allOpen.wk.impE Prf.hyp0)

#print axioms indices_of_projected

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
