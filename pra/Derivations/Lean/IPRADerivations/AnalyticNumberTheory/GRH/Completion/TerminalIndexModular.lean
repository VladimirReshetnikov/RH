import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexGammaModulo

/-! Local lattice recovery from polynomial quotient identities for
the auxiliary gamma and both selected cofactors. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes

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

variable {n : ℕ} {Γ : List (Fm PTm n)} (c : Changes) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def modular (p x H u B T U V C E W Z e f w z i j : PTm n) :=
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (degree a) p x
  let L := inst2 (c.leftTable a r) p x
  let R := inst2 (c.rightTable a r) p x
  let t := request s one τ h p x
  paired F.F (twisted F (inst2 c.twistLeft p x) (inst2 c.twistRight p x) d).D F.D F.Z m ⋏
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  nonzero (determinant B m) ⋏
  carries p (mul (scaleMatrix (gainFactor s r p x) m) (action F.F (changed F L R).D m) m) B B T m ⋏
  stable p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t B U ⋏
  stable p F.modulus m (inst2 c.selectedRight p x) k d E f Z z j t B V

theorem local_modular (g v : PTm 2) (p x H u B T U V C E W Z e f w z i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hsrc : Γ ⊢[PRAAx] c.modular a s τ h r p x H u B T U V C E W Z e f w z i j) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x B := by
  dsimp only [modular] at hsrc
  ipra_rcases hsrc as ⟨volume,len,gamma,rk,gain,left,right⟩
  let d := inst2 (degree a) p x
  have id : Γ ⊢[PRAAx] identity (atInput (a.field r) x) (scalarAt r x)
      (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
      (inst2 c.selectedLeft p x) d (inst2 c.selectedRight p x) d := by
    rw [left_at,right_at]
    exact computed_modulo (atInput (a.field r) x) (scalarAt r x) d
      (inst2 c.twistLeft p x) (inst2 c.twistRight p x)
      (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x)
      (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x)
      H u hm hr (width_at a r p x) volume len gamma
  have l := inside_of_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm left
  have q := inside_of_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm right
  let t := request s one τ h p x
  let m := scalarAt a.degree x
  exact local_images s P τ h r g v (a.field r) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) d (inst2 c.selectedRight p x) d B T
    (dilate (slack p i t) U m) (dilate (slack p j t) V m)
    hp hm (.andI rk (.andI id (.andI gain (.andI l q))))

#print axioms local_modular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes
