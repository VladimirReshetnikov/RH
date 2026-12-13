import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceColumns

/-! The same labelled observations used in the analytic comparison
supply the initial table in the mixed rectangle test. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexedMatrix (lift)
open TerminalIndexedCompanion (companion)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeSource (observed integers packet observed_data radius_one gap_positive)
open TerminalTraceGenerator (powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (u : PTm 1)

def observedList (a : Data 1) (u : PTm 1) := observed a.modulus a.degree u

theorem observed_at (x : PTm n) :
    scalarAt (observedList a u) x = observed (scalarAt a.modulus x) (scalarAt a.degree x) (scalarAt u x) :=
  TerminalLatticeSource.subst_observed (fun _ => x) _ _ _

theorem observed_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (TerminalTraceGenerator.powers (observedList a u) a.degree) N x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers (observedList a u) a.degree)))) N x := by
  let F := scalarAt a.modulus x
  let m := scalarAt a.degree x
  have t := observed_data F m (scalarAt u x) hm rank
  have eq : scalarAt a.F x = TerminalCrossScalar.rows F m :=
    TerminalCrossScalar.subst_rows (fun _ => x) _ _
  refine root_rectangle_columns s P τ h r a g w (observedList a u) N x (ascending F m)
    (TerminalLatticeSource.size F m) (TerminalLatticeSource.radius F m) (TerminalGeneratorGap.divisor (TerminalLatticeSource.gap F m))
    hm ?_ (radius_one _ _) (TerminalGeneratorGap.positive _ (gap_positive _ _)) ?_ ?_ (packet _ _ int) ?_ ?_ b
  · rw [observed_at]
    exact t.andE₁
  · rw [observed_at]
    exact t.andE₂.andE₁
  · rw [observed_at]
    exact t.andE₂.andE₂.andE₁
  · rw [observed_at]
    exact t.andE₂.andE₂.andE₂
  · rw [eq]
    exact TerminalLatticeCyclic.annihilates _ _ hm

theorem observed_close (v : PTm 1) (d x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] le d (scalarAt u x))
    (hv : Γ ⊢[PRAAx] le d (scalarAt v x)) :
    Γ ⊢[PRAAx] TerminalLatticeChart.labels (scalarAt (observedList a u) x)
      (scalarAt (observedList a v) x) (scalarAt a.degree x) d := by
  rw [observed_at, observed_at]
  exact TerminalLatticeSource.observed_labels _ _ _ _ _ hm rank hd hu hv

#print axioms observed_columns
#print axioms observed_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
