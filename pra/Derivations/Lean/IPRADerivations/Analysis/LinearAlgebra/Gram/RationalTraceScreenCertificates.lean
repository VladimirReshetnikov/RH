import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenReadRepresentative

/-! # Construct both diagonal certificates from one output representative -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col out count)
open MomentParameters (readField rowValues shared)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload retained retained_nonzero)
open TraceDiagram (storeOrder DiagonalAttachments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def certificates (K X L : PTm 2) (b : EntryCongruence 2) (w u s q p : PTm n) :
    DiagonalAttachments n :=
  let get := fun U => inst2 U (inst2 (out K) w u) s
  let read := fun P => inst2 (readField K (row K) P) w u
  let make := fun side =>
    certificate (get L) (get b.top) (get b.combination) (get b.quotient)
      (inst2 (readField K side X) w u) (inst2 (sndT (sndT shared)) w u)
      (read base) (read blocks) (inst2 (sndT (fstT shared)) w u) q p
  ⟨make (row K),make (col K)⟩

theorem certificates_at (d : TraceDiagram 2) (tag X F mask A R L : PTm 2) (b : EntryCongruence 2)
    (w M B H m z g t f y v cfg k q p N E a C x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y (q*p) N E a C)
    (pos : Γ ⊢[PRAAx] le one (q*p)) :
    let s := source N m g t f E C y
    let x₀ := pairT cfg (rowValues k f (q*p) N (storeOrder E a C x))
    let u := params M B H m z g t f y v cfg k (q*p) N E a C x
    let K := PairScan.filter false tag (screened X F) mask
    let pair₀ := pair K X (correction K A)
    let G := (diagram d K).g
    let Z := (pair₀.motions G).read w u
    let r := inst2 (sndT (fstT shared)) w u
    let D := Z.u*(two*r)
    let test := fun Y => projectionRows Y (inst2 (sndT (sndT shared)) w u) (inst2 G w u) Z.blocks (two*r) D
    let c := certificates K X L b w u s q p
    (Γ ⊢[PRAAx] representatives L R mask b M s v g t f N q p) →
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z s v x₀))) →
    (Γ ⊢[PRAAx] c.first.check (test Z.X) D r q ⋏ c.second.check (test Z.Y) D r q) := by
  intro s x₀ u K pair₀ G Z r D test c reps hw
  have kept := retained (mixed := false) (tag := tag) (X := screened X F)
    (g := mask) (H := H) (s := m) (z := z) (y := s) (v := v) (x := x₀) hw
  have nz := retained_nonzero (mix := false) (tag := tag) (X := screened X F)
    (g := mask) (H := H) (s := m) (z := z) (y := s) (v := v) (x := x₀) hw
  have rep := covered reps kept.andE₁ kept.andE₂.andE₂.andE₂.andE₁
  have data := read_representative K L R b w M B H m z g t f y v cfg k q p N E a C x rep
  have item := fun side => read_single d K side X F A R w M B H m z g t f y v cfg k (q*p)
    N E a C x h kept.andE₁
  have left := certificate_check (item (row K) kept.andE₂.andE₁ nz.andE₁) data.andE₁ pos data.andE₂
  have right := certificate_check (item (col K) kept.andE₂.andE₂.andE₁ nz.andE₂) data.andE₁ pos data.andE₂
  have size : Z.u = inst2 G w u+one+(Z.blocks+Z.blocks) := pair₀.read_size (diagram d K) w u
  unfold test D
  rw [size]
  exact .andI left right

#print axioms certificates_at

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
