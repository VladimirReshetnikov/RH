import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenReadSource

/-! # Geometry of every retained pair on either mask

The two bounds on term indices and both nonzero amplitudes come
from the scan. The only geometric input concerns single terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col out count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload retained retained_nonzero)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_source (mix : Bool) (d p : TraceDiagram 2) (b : Cut 2) (tag X F mask A R : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C) :
    let q := source N m g t f E C y
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C x))
    let u := params M B H m z g t f y v cfg k level N E a C x
    let K := PairScan.filter mix tag (screened X F) mask
    let D := diagram d K
    let V := pair K X (correction K A)
    let Z := (V.motions D.g).read w u
    let r := (p.output mix b K).read w u
    let l := (D.prepared b K).read w u
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z q v x₀))) →
    (Γ ⊢[PRAAx] Z.sourceGeometry l r (inst2 (correction K A) w u)) := by
  intro q x₀ u K D V Z r l hw
  have kept := retained (mixed := mix) (tag := tag) (X := screened X F)
    (g := mask) (H := H) (s := m) (z := z) (y := q) (v := v) (x := x₀) hw
  have nz := retained_nonzero (mix := mix) (tag := tag) (X := screened X F)
    (g := mask) (H := H) (s := m) (z := z) (y := q) (v := v) (x := x₀) hw
  have test := fun side => read_single D K side X F A R w M B H m z g t f y v cfg k level N E a C x h kept.andE₁
  exact pair_of_single (R := inst2 R (inst2 (out K) w u) q)
    (V.read_metric mix D p b K w u) (V.read_transport mix D p b K w u) (V.read_size D w u)
    (test (row K) kept.andE₂.andE₁ nz.andE₁) (test (col K) kept.andE₂.andE₂.andE₁ nz.andE₂)

#print axioms retained_source

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
