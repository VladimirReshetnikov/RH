import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSelected

/-! Use quotient-ring equalities for the volume ratio and for the
two scalar factors. This removes the four remaining polynomial and
degree witnesses. Explicit quotient certificates are still accepted. -/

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

open TerminalIndexSplit (paired identity_of_blocks)

def checks (p x : PTm n) :=
  let c := f.changes a
  let d := inst2 (Changes.degree a) p x
  let F := atInput (a.field r) x
  f.ratio a r p x ⋏
  paired F.F F.G (residue F.modulus F.degree (inst2 c.scalarLeft p x) d)
    (residue F.modulus F.degree (inst2 c.scalarRight p x) d) F.degree ⋏
  allowed s τ h r F p x (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) d

theorem checks_of_quotients (p x H u Y y : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] f.determinantTests a s τ h r p x H u Y y) :
    Γ ⊢[PRAAx] f.checks a s τ h r p x := by
  dsimp only [determinantTests] at ht
  ipra_rcases ht as ⟨hy,hv,len,eq,tests⟩
  exact .andI (f.ratio_of_equation a r p x Y y hm hy hv)
    (.andI (gamma_modulo (atInput (a.field r) x) _ _ _ H u hm len eq) tests)

theorem local_checked (g v : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.checks a s τ h r p x) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (f.determinantBasis a s τ h r p x) := by
  let b := atInput (a.field r) x
  let c := f.changes a
  let d := inst2 (Changes.degree a) p x
  let k := scalarAt r x
  let A := inst2 c.selectedLeft p x
  let B := inst2 c.selectedRight p x
  let X := inst2 c.scalarLeft p x
  let Y := inst2 c.scalarRight p x
  have volume := f.volume_at a r p x hm hc ht.andE₁
  have left := basis_factor b.modulus b.degree A k d X b.columnCount hm hr
  have right := basis_factor b.modulus b.degree B k d Y b.columnCount hm hr
  have before := forward_program b (inst2 c.twistLeft p x) (inst2 c.twistRight p x)
    (basis A k d X b.columnCount) (basis B k d Y b.columnCount) d hm (Changes.width_at a r p x)
  have id : Γ ⊢[PRAAx] identity b k (inst2 (c.leftTable a r) p x)
      (inst2 (c.rightTable a r) p x) A d B d := by
    rw [Changes.left_at,Changes.right_at]
    exact identity_of_blocks b k _ _ A d B d _ _ _ _ _ hm volume ht.andE₂.andE₁ left right before
  exact local_from_allowance s P τ h r g v (a.field r) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x) A B d hp hm id ht.andE₂.andE₂

#print axioms checks_of_quotients
#print axioms local_checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
