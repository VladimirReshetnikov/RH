import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceVolume

/-! Recover the local support test from the fixed coordinate comparison,
the volume ratio on the two frames, and the three lattice maps.
The denominator allowance is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalIndexSplit (identity paired changed gainFactor local_images scaleMatrix dilate slack)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (mul)
open TerminalLatticeMap (carries)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def maps (p x H u B T U V C E W Z e b w z i j : PTm n) :=
  let c := f.changes a
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (Changes.degree a) p x
  let L := inst2 (c.leftTable a r) p x
  let R := inst2 (c.rightTable a r) p x
  let t := request s one τ h p x
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  nonzero (determinant B m) ⋏
  carries p (mul (scaleMatrix (gainFactor s r p x) m) (action F.F (changed F L R).D m) m) B B T m ⋏
  stable p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t B U ⋏
  stable p F.modulus m (inst2 c.selectedRight p x) k d E b Z z j t B V

theorem local_from_frame (g v : PTm 2) (p x H u B T U V C E W Z e b w z i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x) (hv : Γ ⊢[PRAAx] f.ratio a r p x)
    (hsrc : Γ ⊢[PRAAx] f.maps a s τ h r p x H u B T U V C E W Z e b w z i j) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x B := by
  exact (f.changes a).local_modular a s P τ h r g v p x H u B T U V C E W Z e b w z i j
    hp hm hr (.andI (f.volume_at a r p x hm hc hv) hsrc)

#print axioms local_from_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
