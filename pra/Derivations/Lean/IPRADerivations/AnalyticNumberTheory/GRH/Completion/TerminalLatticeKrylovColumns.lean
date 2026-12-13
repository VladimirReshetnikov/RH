import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovProgram

/-! Compute the pivot clock and the Hankel observation from the
original Gram generator. Only the exceptional primes require local
data. No extension of the trace window is needed for this test. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel subst_hankel subst_nonsingular)
open TerminalStandardBasis (simple)
open TerminalWeightedPair (atInput)
open TerminalLatticeKrylov (existsLocal local_residues)
open TerminalLatticeDescent (loss)
open TerminalLatticeApprox (witness)
open TerminalGeneratorRank (certified denominator)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

theorem krylov_columns (N x H Q D : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt T x) (scalarAt a.degree x) H Q D)
    (hd : Γ ⊢[PRAAx] le (denominator (scalarAt a.degree x) H Q) D)
    (ht : Γ ⊢[PRAAx] krylovNeeded s P τ h r a g w (TerminalTraceGenerator.powers T a.degree) N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g)
      (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  refine all_hankel_residues _ _ _ _ _ _ _ _ _ _ _ hm ?_
    (krylov_residues _ _ _ _ _ _ _ _ _ _ _ hm ht)
  unfold traces at hg
  ipra_rcases hg as ⟨len,hH,hQ,b,sep,ok⟩
  have e : scalarAt (TerminalTraceGenerator.powers T a.degree) x = TerminalTraceGenerator.powers (scalarAt T x) (scalarAt a.degree x) := by
    simp only [scalarAt,TerminalTraceGenerator.subst_powers]
  rw [e]
  exact certified _ _ _ _ _ len hH hQ b sep hd ok

#print axioms krylov_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
