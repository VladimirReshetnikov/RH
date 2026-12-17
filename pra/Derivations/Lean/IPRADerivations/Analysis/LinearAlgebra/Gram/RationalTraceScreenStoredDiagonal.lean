import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenGraphRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRetained

/-! # All diagonal lattice data from the unpaired source list

The order and the similarity are given once. No assumption on an
individual pair is needed beyond membership in the retained list. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count)
open MomentParameters (rowValues)
open RationalCoupled (traceSimilarity)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload)
open TraceDiagram (storeOrder storedMatrix orderAt squareTrace read_limits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stored_diagonal (d : TraceDiagram 2) (c : Cut 2) (X F mask A R : PTm 2)
    (w M B H m g t f y v cfg k level N E a C P x W Q D i : PTm n)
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
    let p := (Z.graphProgram d₁).prepared b K
    let r := (p.output false b K).read w u
    let l := (d₁.prepared b K).read w u
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z q v x₀))) →
    (Γ ⊢[PRAAx] (Z.read w u).latticeDataAt false l r (inst2 storedMatrix w u)
      (inst2 (correction K A) w u) W Q D i) := by
  intro q z x₀ u K b d₀ V Z d₁
  dsimp only
  rw [graph_lattice]
  intro hw
  let p := d₁.prepared b K
  let r := (p.output false b K).read w u
  let l := (d₁.prepared b K).read w u
  let extra := storeOrder E a C (pairT P x)
  have geo := retained_source false d₁ p b (labels c X A) X F mask A R
    w M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x) h hw
  have eq := read_first (Γ := Γ) d₁ p c K X A w M B H m z g t f y v cfg k level N E a C P x
  have cell := diagonal_cell d₁ p c X F mask A w M B H m g t f y v cfg k level N E a C P x hw
  have good := read_positive p false b K w M B H m z q v cfg k f level N extra pos
  have fit := read_limits (Γ := Γ) (Z.withTests d₀ b K) p false b K Z.u w u
  have idx := p.read_indices (Γ := Γ) false (computed c X) K w M B H m z
    (header m g t f (tables N E C (pairT P y))) v cfg k f level N extra
  have sim := d₁.read_similarity false b K w M B H m z q v cfg k level x norm
  have data := d₁.stored_data false b K w M B H m z q v cfg k level N (pairT P x) ord sq
  exact diagonal_data (z := Z.read w u) (d := l) (r := r) (P := inst2 storedMatrix w u)
    (A := inst2 (correction K A) w u) (X := W) (q := Q) (D := D) (i := i)
    (V.read_metric false d₀ p b K w u) (V.read_chart false d₀ p b K w u)
    (V.read_transport false d₀ p b K w u) (V.read_size d₀ w u)
    (Z.read_tests false d₀ p b K w u) good fit idx sim geo eq cell data

#print axioms stored_diagonal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
