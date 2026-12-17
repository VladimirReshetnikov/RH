import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenLabelRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRetained

/-! # The mixed rank search from the original, unpaired list -/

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

theorem mixed_of_terms (d : TraceDiagram 2) (c : Cut 2) (X F mask A R : PTm 2)
    (M B H m g t f y v cfg k level N E a C P x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f (pairT P y) level N E a C) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter true (labels c X A) (screened X F) mask
    let J := count K M B (payload H m z q v x₀)
    let V := pair K X (correction K A)
    (Γ ⊢[PRAAx] V.searchRows (diagram d K) (computed c X).fixedIndex K J u) := by
  intro q z x₀ u K J V
  let D := diagram d K
  let Z := V.motions D.g
  let b := (computed c X).fixedIndex
  let p := ((Z.rankSections D b K).program Z D).prepared b K
  apply labelled_search d c X F mask A M B H m g t f y v cfg k level N E a C P x
  refine .allI (.impI ?_)
  have test : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      (terms X F A R M B m g t f (pairT P y) level N E a C).shift := h.shift.wk
  have hw : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift J) := Prf.hyp0
  simp only [J,x₀,z,q,Fm.shift,Syn.shift,subst_terms,subst_params,subst_count,subst_payload,
    subst_source,TraceDiagram.subst_storeOrder,rowValues,subst_pairT] at hw test ⊢
  exact retained_source true d p b (labels c X A) X F mask A R (var 0)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ test hw

#print axioms mixed_of_terms

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
