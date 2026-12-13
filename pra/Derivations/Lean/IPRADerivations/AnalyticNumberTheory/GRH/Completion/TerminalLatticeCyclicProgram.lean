import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceColumns

/-! The finite-prime program reads only the integral polynomial
and its companion traces. The separated grid used to prove rank
does not enter the pivot clock or any local test. -/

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
open TerminalLatticeSource (integers)
open TerminalLatticeCyclic (integer_rank exact_moments initial_prefix annihilates)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

def arithmeticTable (a : Data 1) := TerminalLatticeCyclic.moments a.modulus a.degree

theorem arithmetic_at (x : PTm n) :
    scalarAt (arithmeticTable a) x = TerminalLatticeCyclic.moments (scalarAt a.modulus x) (scalarAt a.degree x) :=
  TerminalLatticeCyclic.subst_moments (fun _ => x) _ _

theorem arithmetic_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (arithmeticTable a) N x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x := by
  refine rectangle_columns s P τ h r a g w (arithmeticTable a) N x _ _ hm hm ?_ ?_ ?_ b
  · rw [arithmetic_at]
    exact integer_rank _ _ hm int rank
  · rw [arithmetic_at]
    exact initial_prefix _ _ _ _ (exact_moments _ _ int)
  · rw [show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
      TerminalCrossScalar.subst_rows (fun _ => x) _ _]
    exact annihilates _ _ hm

#print axioms arithmetic_at
#print axioms arithmetic_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
