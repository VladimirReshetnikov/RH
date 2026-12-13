import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicEquation

/-! Compute the original observation table for a supplied integral
monic modulus. Its Euler rank and the local mixed rectangles suffice.
No numerical observations or trace witnesses have to be supplied. -/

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
open TerminalLatticeSource (grid integers packet grid_data radius_one gap_positive)
open TerminalTraceGenerator (powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (u : PTm 1)

def sourceList (a : Data 1) (u : PTm 1) := grid a.modulus a.degree u

def sourceOperator (F m : PTm n) := lift (companion (ascending F m) m) m

theorem supplied_at (x : PTm n) :
    scalarAt (sourceList a u) x = grid (scalarAt a.modulus x) (scalarAt a.degree x) (scalarAt u x) :=
  TerminalLatticeSource.subst_grid (fun _ => x) _ _ _

theorem supplied_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (TerminalTraceGenerator.powers (sourceList a u) a.degree) N x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers (sourceList a u) a.degree)))) N x := by
  let F := scalarAt a.modulus x
  let m := scalarAt a.degree x
  have t := grid_data F m (scalarAt u x) hm rank
  have eq : scalarAt a.F x = TerminalCrossScalar.rows F m :=
    TerminalCrossScalar.subst_rows (fun _ => x) _ _
  refine root_rectangle_columns s P τ h r a g w (sourceList a u) N x (ascending F m)
    (TerminalLatticeSource.size F m) (TerminalLatticeSource.radius F m) (TerminalLatticeSource.gap F m)
    hm ?_ (radius_one _ _) (gap_positive _ _) ?_ ?_ (packet _ _ int) ?_ ?_ b
  · rw [supplied_at]
    exact t.andE₁
  · rw [supplied_at]
    exact t.andE₂.andE₁
  · rw [supplied_at]
    exact t.andE₂.andE₂.andE₁
  · rw [supplied_at]
    exact t.andE₂.andE₂.andE₂
  · rw [eq]
    exact TerminalLatticeCyclic.annihilates _ _ hm

#print axioms supplied_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
