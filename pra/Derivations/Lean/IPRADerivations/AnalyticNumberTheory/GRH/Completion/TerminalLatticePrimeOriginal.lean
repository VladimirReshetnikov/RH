import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeOriginal

/-! At exceptional primes the two lists J, K certify relations
of the original selected determinants. They are used only in the
proof. The prime-local basis program is independent of them. -/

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

open TerminalIndexSplit (originalPrices local_from_original)
open TerminalEffectiveColumns (tests)
open TerminalStandardBasis (exceptions simple chosen)

def originalChecks (p x J K : PTm n) :=
  let c := f.changes a
  let d := inst2 (Changes.degree a) p x
  let b := atInput (a.field r) x
  f.ratio a r p x ⋏
  gamma b.modulus b.degree b.G (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d ⋏
  originalPrices s τ h r b p x (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) d J K

theorem original_local (g v : PTm 2) (p x J K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.originalChecks a s τ h r p x J K) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (inst2 (f.selectedProgram a s τ h r) p x) := by
  rw [selectedProgram_at]
  let c := f.changes a
  have id := c.identity_at a r p x hm hr (.andI (f.volume_at a r p x hm hc ht.andE₁) ht.andE₂.andE₁)
  exact local_from_original s P τ h r g v (a.field r) p x
    (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x) (inst2 (Changes.degree a) p x)
    J K hp hm id ht.andE₂.andE₂

variable (g v J K : PTm 2)

def originalNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let b := a.field r
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (b.A r) z) (scalarAt a.degree z)) ⟶
    f.originalChecks a s τ h r (var 0) z (inst2 J (var 0) z) (inst2 K (var 0) z))

theorem all_from_original (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.originalNeeded a s P τ h r g v J K N x) :
    let b := a.field r
    Γ ⊢[PRAAx] tests s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree
      (chosen s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree (f.selectedProgram a s τ h r)) N x := by
  refine TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm,hr,hc] using [subst_original,subst_scalarAt]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact f.original_local a s P τ h r g v (var 0) (Syn.shift x)
    (inst2 J (var 0) (Syn.shift x)) (inst2 K (var 0) (Syn.shift x)) hp hm hr hc t

#print axioms original_local
#print axioms all_from_original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
