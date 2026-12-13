import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxWitness

/-! At exceptional primes the congruence matrices can be existential.
Only the predetermined observation program is used to compute the
pivot clock and ultimately the effective columns. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel subst_hankel subst_nonsingular)
open TerminalStandardBasis (simple)
open TerminalLatticeApprox (witness witness_hankel witness_scalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w G V : PTm 2) (T : PTm 1)

def residuesNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    witness (var 0) (inst2 V (var 0) z) (inst2 G (var 0) z)
      (chargedAction s τ h r a (var 0) z) (scalarAt a.degree z))

def observationProgram : PTm 2 := hankel (scalarAt T (var 1)) (scalarAt a.degree (var 1))

theorem observation_at (p x : PTm n) :
    inst2 (observationProgram a T) p x = hankel (scalarAt T x) (scalarAt a.degree x) := by
  simp only [inst2,observationProgram,subst_hankel,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem all_hankel_residues (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] residuesNeeded s P τ h r a g w (observationProgram a T) (traceLoss a T) N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a T))) N x := by
  refine all_moments _ _ _ _ _ _ _ _ _ _ _ hm ?_
  unfold momentsNeeded
  ipra_enter [hi,hp,bad] with [hn] using [subst_scalarAt,subst_nonsingular]
  have a₀ := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  rw [observation_at,traceLoss_at] at a₀
  rw [observation_at]
  exact witness_hankel _ _ _ _ hp hn a₀

theorem all_scalar_residues (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] residuesNeeded s P τ h r a g w (clearingProgram a V) V N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a V))) N x := by
  refine all_moments _ _ _ _ _ _ _ _ _ _ _ hm ?_
  unfold momentsNeeded
  ipra_enter [hi,hp,bad]
  have a₀ := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  rw [clearing_at] at a₀
  rw [clearing_at]
  exact witness_scalar _ _ _ _ hp a₀

#print axioms observation_at
#print axioms all_hankel_residues
#print axioms all_scalar_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
