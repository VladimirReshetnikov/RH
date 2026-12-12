import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitLocal

/-! Use the standard-basis decision before any cyclic lattice tests.
Only the exceptional primes need local generators and the four
first-column tests. The original frames are fixed for every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectiveColumns (tests)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple exceptions chosen)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1) (D : Local) (g v : PTm 2)

ipra_subst original [coordinates,family,twisted,TerminalIndexSplit.changed,
  TerminalWeightedPair.atInput,TerminalCorrectedGram.Data.F,TerminalIndexResidues.subst_entries,
  subst_pad,subst_left,subst_right,width,TerminalCrossScalar.subst_rows,subst_scalarAt]

def marked (N x : PTm n) :=
  let z := Syn.shift x
  let b := a.field r
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (b.A r) z) (scalarAt a.degree z)) ⟶
    f.powerTests a s τ h r D (var 0) z)

theorem exceptional (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.marked a s P τ h r D g v N x) :
    Γ ⊢[PRAAx] exceptions s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree (D.basis a r) N x := by
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm,hr,hc] using [subst_original,subst_scalarAt]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact f.local_of_power a s P τ h r D g v (var 0) (Syn.shift x) hp hm hr hc t

theorem all_primes (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.marked a s P τ h r D g v N x) :
    let b := a.field r
    Γ ⊢[PRAAx] tests s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree
      (chosen s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree (D.basis a r)) N x :=
  TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _
    (f.exceptional a s P τ h r D g v N x hm hr hc ht)

#print axioms exceptional
#print axioms all_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
