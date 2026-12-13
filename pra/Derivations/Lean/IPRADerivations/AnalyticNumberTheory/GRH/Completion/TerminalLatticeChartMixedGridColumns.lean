import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedGrid

/-! The original determinant column tests now require only
observations of the two generator grids. All charged conjugate
observations and all comparisons of powers are internal. -/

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

theorem grid_columns (N x X Y k R q H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (purePrecision s τ h r a U N x H Q (mixedPrecision s τ h r a U N x H Q)))
    (ht : Γ ⊢[PRAAx] gridReadings s P τ h r a g w U N x
      (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) H (mixedPrecision s τ h r a U N x H Q)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have hd : Γ ⊢[PRAAx] le one (mixedPrecision s τ h r a U N x H Q) :=
    le_trans (le_trans (Common.one_le_succ _) (le_add_right _ _)) (le_add_right _ _)
  have b := tuple_labels _ _ _ _ _ _ _ _ _ ha he
  have d := TerminalLatticeMixed.from_pure _ _ _ _ _ _ _ hg
    (TerminalGeneratorImages.count Y (scalarAt a.degree x) k R q) b
    (le_trans (le_add_right _ _) (le_add_right _ _)) hi
  exact joint_columns s P τ h r a g w U N x X Y k R q H Q L hm hf hg ha he
    (TerminalLatticeMixed.earlier _ _ _ _ _ hd (le_add_right _ _) hi)
    (joint_of_grid s P τ h r a g w U _ _ _ _ _ _ hm hf d hd ht)

#print axioms grid_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
