import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrograms

/-! Apply the noncyclic common lattice at the exceptional primes in
the ordinary trace comparison. All three companion relations and
both signed losses are evaluated at the original prime and datum. -/

set_option autoImplicit false
set_option maxHeartbeats 315000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectiveColumns (tests)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt simple exceptions chosen)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1) (D : SpanWitness) (g v : PTm 2)

def identities (p x : PTm n) :=
  length (inst2 D.volume p x) ≐ succ (inst2 D.volumeDegree p x) ⋏
  f.equation a r p x (inst2 D.volume p x) ⋏
  f.spanTests a s τ h r p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x)
    (inst2 D.left p x) (inst2 D.right p x) (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x) (inst2 D.gramRelation p x)
    (inst2 D.leftRelation p x) (inst2 D.rightRelation p x)

theorem program_test (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.identities a s τ h r D p x) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (inst2 (f.program a s r D) p x) := by
  rw [program_at]
  exact f.local_of_span a s P τ h r g v p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x)
    (inst2 D.left p x) (inst2 D.right p x) (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x) (inst2 D.gramRelation p x)
    (inst2 D.leftRelation p x) (inst2 D.rightRelation p x)
    (inst2 D.volume p x) (inst2 D.volumeDegree p x) hp hm hr hc ht.andE₁ ht.andE₂.andE₁ ht.andE₂.andE₂

def needed (N x : PTm n) :=
  let z := Syn.shift x
  let b := a.field r
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (b.A r) z) (scalarAt a.degree z)) ⟶
    f.identities a s τ h r D (var 0) z)

theorem exceptional_spans (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.needed a s P τ h r D g v N x) :
    Γ ⊢[PRAAx] exceptions s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree (f.program a s r D) N x := by
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm,hr,hc] using [subst_original,subst_scalarAt]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact f.program_test a s P τ h r D g v (var 0) (Syn.shift x) hp hm hr hc t

theorem all_from_spans (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.needed a s P τ h r D g v N x) :
    let b := a.field r
    Γ ⊢[PRAAx] tests s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree
      (chosen s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree (f.program a s r D)) N x :=
  TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _
    (f.exceptional_spans a s P τ h r D g v N x hm hr hc ht)

#print axioms program_test
#print axioms all_from_spans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
