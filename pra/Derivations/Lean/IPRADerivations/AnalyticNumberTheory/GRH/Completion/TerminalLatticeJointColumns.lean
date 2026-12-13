import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTargetColumns

/-! Reduce the determinant columns to local trace readings on a
single generator. The charged operator is computed in the same space.
Only the pure power sums use numerical refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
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

open TerminalLatticeJoint (localTrace targets_of_trace)
open TerminalLatticePolynomial (exactTraces annihilator adjusted subst_exactTraces subst_annihilator)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open TerminalStandardBasis (simple)
open Primes (prime)

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

def primeReadings (p x A d : PTm n) :=
  localTrace p A (adjusted (directCost s τ h r p x) A (scalarAt a.D x) (scalarAt a.G x)
    (scalarAt a.Z x) d (scalarAt a.degree x) (scalarAt (a.auxiliary r) x))
    d (scalarAt a.degree x) (mixedLength a U p x)

def mixedTracesNeeded (N x A d : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶ primeReadings s τ h r a U (var 0) z (Syn.shift A) (Syn.shift d))

theorem reading_targets (p x A d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (t : Γ ⊢[PRAAx] exactTraces A d (scalarAt (coarse U a.degree) x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) A d (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] primeReadings s τ h r a U p x A d) :
    Γ ⊢[PRAAx] primeTargets s τ h r a U p x := by
  have e : scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) :=
    TerminalCrossScalar.subst_rows (fun _ => x) _ _
  have v : scalarAt (a.H r) x = TerminalCorrectedElement.element
      (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
      (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _
  unfold primeTargets
  rw [v,e]
  rw [e] at f
  exact targets_of_trace _ _ _ _ _ _ _ _ _ _ _ _ hd (sequence_length _ _ _) (TerminalCrossScalar.shaped _ _) t f b

theorem trace_targets (N x A d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (t : Γ ⊢[PRAAx] exactTraces A d (scalarAt (coarse U a.degree) x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) A d (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] mixedTracesNeeded s P τ h r a g w U N x A d) :
    Γ ⊢[PRAAx] targetsNeeded s P τ h r a g w U N x := by
  unfold targetsNeeded
  ipra_enter [hi,hp,bad] with [hd,t,f] using [subst_scalarAt,subst_exactTraces,subst_annihilator]
  exact reading_targets _ _ _ _ _ _ _ _ _ _ hd t f (((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

theorem mixed_trace_columns (N x X Y k R q H Q L A d : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (request (scalarAt U x) (scalarAt a.degree x) H Q))
    (hd : Γ ⊢[PRAAx] le one d)
    (t : Γ ⊢[PRAAx] exactTraces A d (scalarAt (coarse U a.degree) x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) A d (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] mixedTracesNeeded s P τ h r a g w U N x A d) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  exact target_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hf hg ha he hi
    (trace_targets _ _ _ _ _ _ _ _ _ _ _ _ _ hd t f b)

#print axioms reading_targets
#print axioms trace_targets
#print axioms mixed_trace_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
