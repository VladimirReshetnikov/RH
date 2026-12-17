import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCertificateRows

/-! # Choose how to supply diagonal indices

A direct factorization can be preferable on a specific pair.
A congruence on a representative is shared by the entire output. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload)
open TraceDiagram (storeOrder DiagonalAttachments MotionPair)

inductive IndexSource (n : ℕ) where
  | direct (frames : DiagonalAttachments (n+1))
  | byOutput (L : PTm 2) (b : EntryCongruence 2)

namespace IndexSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frames (a : IndexSource n) (K X : PTm 2) (u s q p : PTm n) :=
  match a with
  | .direct data => data
  | .byOutput L b => certificates K X L b (var 0) (Syn.shift u) (Syn.shift s) (Syn.shift q) (Syn.shift p)

def checks (a : IndexSource n) (Z : MotionPair 2) (G mask R : PTm 2)
    (J u M s v g t f N q p : PTm n) :=
  match a with
  | .direct data => projected Z G J u q data
  | .byOutput L b => representatives L R mask b M s v g t f N q p

theorem indices (sourceOfIndex : IndexSource n) (d : TraceDiagram 2) (tag X F mask A R : PTm 2)
    (M B H m z g t f y v cfg k q p N E a C x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y (q*p) N E a C)
    (pos : Γ ⊢[PRAAx] le one (q*p)) :
    let s := source N m g t f E C y
    let x₀ := pairT cfg (rowValues k f (q*p) N (storeOrder E a C x))
    let u := params M B H m z g t f y v cfg k (q*p) N E a C x
    let K := PairScan.filter false tag (screened X F) mask
    let pair₀ := pair K X (correction K A)
    let G := (diagram d K).g
    let Z := pair₀.motions G
    let J := count K M B (payload H m z s v x₀)
    (Γ ⊢[PRAAx] sourceOfIndex.checks Z G mask R J u M s v g t f N q p) →
    (Γ ⊢[PRAAx] projected Z G J u q (sourceOfIndex.frames K X u s q p)) := by
  cases sourceOfIndex with
  | direct _ => exact fun checks => checks
  | byOutput L b =>
    exact projected_of_representatives d tag X F mask A R L b
      M B H m z g t f y v cfg k q p N E a C x h pos

#print axioms indices

end IndexSource
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
