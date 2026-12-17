import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenLabelCell

/-! # The screened mixed rank test from the source geometry alone

Use the computed action labels. Neither comparison of the induced
actions nor a character test is required as a row hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count subst_count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload subst_payload)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceRows (d : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2) (J u : PTm n) :=
  let D := diagram d K
  let Z := (pair K X A).motions D.g
  let b := (computed c X).fixedIndex
  let s := Z.rankSections D b K
  let p := (s.program Z D).prepared b K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true b K).read (var 0) (Syn.shift u)
    let l := (D.prepared b K).read (var 0) (Syn.shift u)
    (Z.read (var 0) (Syn.shift u)).sourceGeometry l r (inst2 A (var 0) (Syn.shift u)))

theorem labelled_search (d : TraceDiagram 2) (c : Cut 2) (X F mask A : PTm 2)
    (M B H m g t f y v cfg k level N E a C P x : PTm n) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter true (labels c X A) (screened X F) mask
    let J := count K M B (payload H m z q v x₀)
    let V := pair K X (correction K A)
    (Γ ⊢[PRAAx] sourceRows d c K X (correction K A) J u) →
    (Γ ⊢[PRAAx] V.searchRows (diagram d K) (computed c X).fixedIndex K J u) := by
  intro q z x₀ u K J V src
  let D := diagram d K
  let Z := V.motions D.g
  let b := (computed c X).fixedIndex
  let p := ((Z.rankSections D b K).program Z D).prepared b K
  apply search_rows d c (labels c X A) X F mask (correction K A)
    M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
  refine .allI (.impI ?_)
  have test := src.allOpen.wk.impE Prf.hyp0
  have hw : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift J) := Prf.hyp0
  simp only [J,x₀,u,z,q,Syn.shift,subst_params,subst_count,subst_payload,subst_source,
    TraceDiagram.subst_storeOrder,rowValues,subst_pairT] at hw test ⊢
  exact labelled_cell d p c X F mask A (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw test

#print axioms labelled_search

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
