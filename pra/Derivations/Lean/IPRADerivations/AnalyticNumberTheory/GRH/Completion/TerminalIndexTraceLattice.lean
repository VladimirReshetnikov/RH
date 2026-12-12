import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLocalCofactor

/-! Test the trace-field stacks on an arbitrary local lattice.
The two selected changes may have different cofactor exponents.
The gain and both cofactor actions are all read in this one basis. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalIndexSplit (changed gainFactor local_images scaleMatrix dilate slack)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (mul)
open TerminalLatticeMap (carries)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (c : Changes) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def lattice (p x B T U V C E W Z e f w z i j : PTm n) :=
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (degree a) p x
  let L := inst2 (c.leftTable a r) p x
  let R := inst2 (c.rightTable a r) p x
  let t := request s one τ h p x
  c.twistTests a r p x ⋏ nonzero (determinant B m) ⋏
  carries p (mul (scaleMatrix (gainFactor s r p x) m) (action F.F (changed F L R).D m) m) B B T m ⋏
  stable p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t B U ⋏
  stable p F.modulus m (inst2 c.selectedRight p x) k d E f Z z j t B V

theorem local_lattice (g v : PTm 2) (p x B T U V C E W Z e f w z i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hsrc : Γ ⊢[PRAAx] c.lattice a s τ h r p x B T U V C E W Z e f w z i j) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x B := by
  dsimp only [lattice] at hsrc
  ipra_rcases hsrc as ⟨twists,rk,gain,left,right⟩
  have id := c.identity_at a r p x hm hr twists
  have l := inside_of_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm left
  have q := inside_of_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm right
  let d := inst2 (degree a) p x
  let t := request s one τ h p x
  let m := scalarAt a.degree x
  exact local_images s P τ h r g v (a.field r) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) d (inst2 c.selectedRight p x) d B T
    (dilate (slack p i t) U m) (dilate (slack p j t) V m)
    hp hm (.andI rk (.andI id (.andI gain (.andI l q))))

#print axioms local_lattice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes
