import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenDiagonal

/-! # Both rank searches at a retained diagonal pair -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload retained_nonzero)
open TraceDiagram (storeOrder)
open TraceDiagram (MotionPair keys)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameCell (Z : MotionPair n) (l : TraceDiagram n) (r : PairRow n) :=
  let h := two*r.f
  let p := l.atRow false r
  sameAction Z l r ⋏
    p.searchCell (keys r).left (Z.sourceModel Z.X h) Z.u r.N r.f Z.X ⋏
    p.searchCell (keys r).right (Z.sourceModel Z.Y h) Z.u r.N r.f Z.Y

theorem diagonal_cell (d p : TraceDiagram 2) (c : Cut 2) (X F mask A : PTm 2)
    (w M B H m g t f y v cfg k level N E a C P x : PTm n) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter false (labels c X A) (screened X F) mask
    let b := (computed c X).fixedIndex
    let D := diagram d K
    let Z := ((pair K X (correction K A)).motions D.g).read w u
    let r := (p.output false b K).read w u
    let l := (D.prepared b K).read w u
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z q v x₀))) →
    (Γ ⊢[PRAAx] sameCell Z l r) := by
  intro q z x₀ u K b D Z r l hw
  have eq := same_action d p c X F mask A w M B H m g t f y v cfg k level N E a C P x hw
  have nz := retained_nonzero (mix := false) (tag := labels c X A) (X := screened X F)
    (g := mask) (H := H) (s := m) (z := z) (y := q) (v := v) (x := x₀) hw
  have size := (pair K X (correction K A)).read_size D w u
  have vals := fun side => read_entries (Γ := Γ) D c K side X w M B H m z g t f (pairT P y)
    v cfg k level N E a C (pairT P x)
  have chars := fun side => read_character (Γ := Γ) K side X F w M B H m z (pw N (two*f)) g t f
    (tables N E C (pairT P y)) v cfg k level N (storeOrder E a C (pairT P x))
  refine .andI eq (.andI ?_ ?_)
  · exact search_of_entries size (vals (row K)) (chars (row K) nz.andE₁)
  · exact search_of_entries size (vals (col K)) (chars (col K) nz.andE₂)

#print axioms diagonal_cell

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
