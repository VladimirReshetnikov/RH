import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeLocal

/-! Combine the exceptional coefficient inequalities with the
existing easy-prime branch. Only the frame, the volume and gamma
quotients, and the two cofactor data enter the program or guards. -/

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

structure ValueWitness where
  volume : PTm 2
  volumeDegree : PTm 2
  gamma : PTm 2
  gammaDegree : PTm 2
  left : PTm 2
  right : PTm 2
  leftDegree : PTm 2
  rightDegree : PTm 2
  leftQuotient : PTm 2
  rightQuotient : PTm 2
  leftWidth : PTm 2
  rightWidth : PTm 2
  leftLoss : PTm 2
  rightLoss : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1) (D : ValueWitness) (g v : PTm 2)

def valueProgram : PTm 2 :=
  f.spanBasis a s r (var 0) (var 1) D.left D.right D.leftDegree D.rightDegree

theorem valueProgram_at (p x : PTm n) :
    inst2 (f.valueProgram a s r D) p x =
      f.spanBasis a s r p x (inst2 D.left p x) (inst2 D.right p x)
        (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) := by
  simp only [valueProgram,inst2,subst_spanBasis,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def valueIdentities (p x : PTm n) :=
  length (inst2 D.volume p x) ≐ succ (inst2 D.volumeDegree p x) ⋏
  f.equation a r p x (inst2 D.volume p x) ⋏
  f.valueTests a s τ h r p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x)
    (inst2 D.left p x) (inst2 D.right p x) (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x)

theorem value_test (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.valueIdentities a s τ h r D p x) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (inst2 (f.valueProgram a s r D) p x) := by
  rw [valueProgram_at]
  exact f.local_of_values a s P τ h r g v p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x)
    (inst2 D.left p x) (inst2 D.right p x) (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x)
    (inst2 D.volume p x) (inst2 D.volumeDegree p x) hp hm hr hc ht.andE₁ ht.andE₂.andE₁ ht.andE₂.andE₂

def valueNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let b := a.field r
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (b.A r) z) (scalarAt a.degree z)) ⟶
    f.valueIdentities a s τ h r D (var 0) z)

theorem exceptional_values (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.valueNeeded a s P τ h r D g v N x) :
    Γ ⊢[PRAAx] exceptions s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree (f.valueProgram a s r D) N x := by
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm,hr,hc] using [subst_original,subst_scalarAt]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact f.value_test a s P τ h r D g v (var 0) (Syn.shift x) hp hm hr hc t

theorem all_from_values (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.valueNeeded a s P τ h r D g v N x) :
    let b := a.field r
    Γ ⊢[PRAAx] tests s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree
      (chosen s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree (f.valueProgram a s r D)) N x :=
  TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _
    (f.exceptional_values a s P τ h r D g v N x hm hr hc ht)

#print axioms value_test
#print axioms all_from_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
