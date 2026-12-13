import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedProbes

/-! The exact rational table uses the original power traces. Its
local tests can enter the determinant descent immediately. Only the
pure generator moments require a finer numerical grid. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeChart (coarse horizon labels subst_labels resolution request
  integerMoments rounded_refinement)
open TerminalGeneratorBounds (factor)
open TerminalGeneratorImages (images)
open TerminalGeneratorObservations (comparisonRows at_image)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (action localTargets probes_of_targets)
open TerminalStandardBasis (simple)
open Primes (prime)

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

def primeTargets (p x : PTm n) :=
  localTargets p (directCost s τ h r p x) (scalarAt (coarse U a.degree) x)
    (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) (mixedLength a U p x)

def targetsNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶ primeTargets s τ h r a U (var 0) z)

theorem exact_probes (N x : PTm n)
    (ht : Γ ⊢[PRAAx] targetsNeeded s P τ h r a g w U N x) :
    Γ ⊢[PRAAx] probesNeeded s P τ h r a g w (coarse U a.degree) N x := by
  unfold probesNeeded
  ipra_enter [hi,hp,bad]
  ipra_scope p sh Δ shifting [x]
  have aeq : chargedAction s τ h r a p x' =
      action (directCost s τ h r p x') (scalarAt a.F x') (scalarAt (a.H r) x') (scalarAt a.degree x') := by
    unfold chargedAction action
    rw [show scalarAt (a.A r) x' = RationalMonicScalarNorm.multiplicationMatrix
      (scalarAt a.F x') (scalarAt (a.H r) x') (scalarAt a.degree x') from
      RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x') _ _ _]
  change Δ ⊢[PRAAx] TerminalLatticeDescent.probes p
    (TerminalTraceRecovery.hankel (scalarAt (coarse U a.degree) x') (scalarAt a.degree x'))
    (chargedAction s τ h r a p x') (scalarAt a.degree x')
  rw [aeq]
  exact probes_of_targets _ _ _ _ _ _ (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

theorem target_columns (N x X Y k R q H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (request (scalarAt U x) (scalarAt a.degree x) H Q))
    (ht : Γ ⊢[PRAAx] targetsNeeded s P τ h r a g w U N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  exact tuple_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hf hg ha he hi
    (exact_probes _ _ _ _ _ _ _ _ _ _ _ ht)

#print axioms exact_probes
#print axioms target_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
