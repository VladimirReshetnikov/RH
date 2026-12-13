import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedCofactor

/-! Both pure and mixed probes can be supplied by integer
proximity at one chosen precision. The mixed traces use the
prime-free cofactor of the corresponding power column. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeChart (coarse horizon request refinement tracks subst_tracks)
open TerminalTraceRecovery (hankel)
open TerminalStandardBasis (simple)
open TerminalLatticeMixed (charge cut readings measured)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

open TerminalLatticeChart (spanLength depth resolution rounded_refinement integerMoments
  refined_survey same_hankel)
open TerminalGeneratorObservations (comparisonRows)

def integralReadings (N x B D : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    TerminalLatticeMixed.integerOrbit (var 0) (Syn.shift B) (chargedAction s τ h r a (var 0) z) m
      (mixedLength a U (var 0) z) (Syn.shift D))

theorem rational_readings (N x B D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (w' : Γ ⊢[PRAAx] integralReadings s P τ h r a g w U N x B D) :
    Γ ⊢[PRAAx] mixedReadings s P τ h r a g w U N x B D := by
  unfold mixedReadings
  ipra_enter [hi,hp,bad] with [hd]
  exact TerminalLatticeMixed.integer_readings _ _ _ _ _ _ hp hd
    (((w'.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

theorem integer_columns (N x X Y k R q H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (mixedPrecision s τ h r a U N x H Q))
    (ht : Γ ⊢[PRAAx] integralReadings s P τ h r a g w U N x
      (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (mixedPrecision s τ h r a U N x H Q)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have hd : Γ ⊢[PRAAx] le one (mixedPrecision s τ h r a U N x H Q) :=
    le_trans (le_trans (Common.one_le_succ _) (le_add_right _ _)) (le_add_right _ _)
  exact mixed_columns s P τ h r a g w U N x X Y k R q H Q L hm hf hg ha he hi
    (rational_readings _ _ _ _ _ _ _ _ _ _ _ _ _ hd ht)

#print axioms integer_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
