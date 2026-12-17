import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCells
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchRows

/-! # Screened mixed rows from geometry and the equal-action comparison

Both sides use one motion program. The actual pair filter supplies
the two nonvanishing statements at every retained index. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload nonzero_rows nonzeroRows)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def geometryRows (d : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2) (J u : PTm n) :=
  let D := diagram d K
  let Z := (pair K X A).motions D.g
  let b := (computed c X).fixedIndex
  let s := Z.rankSections D b K
  let p := (s.program Z D).prepared b K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true b K).read (var 0) (Syn.shift u)
    let l := (D.prepared b K).read (var 0) (Syn.shift u)
    geometry (Z.read (var 0) (Syn.shift u)) l r (inst2 A (var 0) (Syn.shift u)))

theorem search_of_rows (d : TraceDiagram 2) (c : Cut 2) (K X F A : PTm 2)
    (J M B H m z g t f y v cfg k level N E a C x : PTm n) :
    let p := source N m g t f E C y
    let u := params M B H m z g t f y v cfg k level N E a C x
    (Γ ⊢[PRAAx] nonzeroRows (screened X F) K J u p m) →
    (Γ ⊢[PRAAx] geometryRows d c K X A J u) →
    (Γ ⊢[PRAAx] (pair K X A).searchRows (diagram d K) (computed c X).fixedIndex K J u) := by
  intro p u kept tests
  let D := diagram d K
  let Z := (pair K X A).motions D.g
  let b := (computed c X).fixedIndex
  let P := ((Z.rankSections D b K).program Z D).prepared b K
  refine .allI (.impI ?_)
  have nz := kept.allOpen.wk.impE Prf.hyp0
  have geom := tests.allOpen.wk.impE Prf.hyp0
  simp only [u,p,Syn.shift,subst_params,subst_source] at nz geom ⊢
  exact search_cells d P c K X F A (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nz geom

theorem search_rows (d : TraceDiagram 2) (c : Cut 2) (tag X F mask A : PTm 2)
    (M B H m z g t f y v cfg k level N E a C x : PTm n) :
    let p := source N m g t f E C y
    let u := params M B H m z g t f y v cfg k level N E a C x
    let K := PairScan.filter true tag (screened X F) mask
    let J := count K M B (payload H m z p v (pairT cfg (rowValues k f level N (storeOrder E a C x))))
    (Γ ⊢[PRAAx] geometryRows d c K X A J u) →
    (Γ ⊢[PRAAx] (pair K X A).searchRows (diagram d K) (computed c X).fixedIndex K J u) := by
  intro p u K J tests
  have nz := nonzero_rows (Γ := Γ) true tag (screened X F) mask M B H m z p v
    (pairT cfg (rowValues k f level N (storeOrder E a C x)))
  exact search_of_rows d c K X F A J M B H m z g t f y v cfg k level N E a C x nz tests

#print axioms search_of_rows
#print axioms search_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
