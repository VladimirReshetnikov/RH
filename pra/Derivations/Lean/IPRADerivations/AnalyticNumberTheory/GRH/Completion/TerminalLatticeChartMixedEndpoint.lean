import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedIntegers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedLabels

/-! Derive the fine generator bound from the original labelled
data. For each exceptional prime one list of conjugate observations
gives the column tests through ordinary mixed power sums. -/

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

def jointReadings (N x B H D : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    TerminalLatticeMixed.conjugates (var 0) (Syn.shift B) (chargedAction s τ h r a (var 0) z) m
      (mixedLength a U (var 0) z) (Syn.shift H) (Syn.shift D))

theorem joint_readings (N x B H D : PTm n) (hh : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] le one D)
    (b : Γ ⊢[PRAAx] TerminalGeneratorHankel.images B (scalarAt a.degree x) H)
    (w' : Γ ⊢[PRAAx] jointReadings s P τ h r a g w U N x B H D) :
    Γ ⊢[PRAAx] integralReadings s P τ h r a g w U N x B D := by
  unfold integralReadings
  ipra_enter [hi,hp,bad] with [hh,hd,b] using [subst_scalarAt]
  exact TerminalLatticeMixed.from_conjugates _ _ _ _ _ _ _ hh hd b
    (((w'.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

theorem joint_columns (N x X Y k R q H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (mixedPrecision s τ h r a U N x H Q))
    (ht : Γ ⊢[PRAAx] jointReadings s P τ h r a g w U N x
      (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (one+H) (mixedPrecision s τ h r a U N x H Q)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have hd : Γ ⊢[PRAAx] le one (mixedPrecision s τ h r a U N x H Q) :=
    le_trans (le_trans (Common.one_le_succ _) (le_add_right _ _)) (le_add_right _ _)
  have b := tuple_labels _ _ _ _ _ _ _ _ _ ha he
  have l : Γ ⊢[PRAAx] le one (resolution (scalarAt a.degree x) H Q) :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  have u := TerminalLatticeChart.labelled_height _ _ _ _ _ l hg.andE₂.andE₂.andE₂.andE₁ b
  exact integer_columns s P τ h r a g w U N x X Y k R q H Q L hm hf hg ha he hi
    (joint_readings _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_add_right _ _) hd u ht)

#print axioms joint_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
