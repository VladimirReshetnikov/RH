import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChangedGram

/-! The selected polynomial tables determine the inverse elements
and their lattice. Keep the original volume and gamma comparisons,
with a norm test and three signed slope tests at each bad prime. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (identity allowed basisFor local_from_allowance)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def determinantBasis (p x : PTm n) :=
  let c := f.changes a
  basisFor s τ h r (atInput (a.field r) x) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) (inst2 (Changes.degree a) p x)

def determinantTests (p x H u Y y : PTm n) :=
  let c := f.changes a
  let d := inst2 (Changes.degree a) p x
  let F := atInput (a.field r) x
  length Y ≐ succ y ⋏ f.equation a r p x Y ⋏
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  allowed s τ h r F p x (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) d

theorem local_selected (g v : PTm 2) (p x H u Y y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.determinantTests a s τ h r p x H u Y y) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (f.determinantBasis a s τ h r p x) := by
  let c := f.changes a
  let d := inst2 (Changes.degree a) p x
  dsimp only [determinantTests] at ht
  ipra_rcases ht as ⟨hy,hv,len,eq,tests⟩
  have volume := f.volume_at a r p x hm hc (f.ratio_of_equation a r p x Y y hm hy hv)
  have id : Γ ⊢[PRAAx] identity (atInput (a.field r) x) (scalarAt r x)
      (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
      (inst2 c.selectedLeft p x) d (inst2 c.selectedRight p x) d := by
    rw [Changes.left_at,Changes.right_at]
    exact computed_modulo (atInput (a.field r) x) (scalarAt r x) d
      (inst2 c.twistLeft p x) (inst2 c.twistRight p x)
      (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x)
      (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x)
      H u hm hr (Changes.width_at a r p x) volume len eq
  exact local_from_allowance s P τ h r g v (a.field r) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) d hp hm id tests

#print axioms local_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
