import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksBasis

/-! Reduce the exceptional column tests to an invertible basis
with two integral conjugates. The model, trace comparison and
annihilating polynomial are shared by all exceptional primes. -/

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
open TerminalLatticeDescent (loss)
open TerminalLatticeApprox (witness)
open TerminalLatticePolynomial (annihilator exactTraces subst_annihilator subst_exactTraces)
open TerminalLatticeBlocks (of_basis)
open TerminalGeneratorRank (certified denominator)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def conjugatesNeeded (N x M d : PTm n) :=
  let z := Syn.shift x
  let b := atInput a z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) b.degree) ⟶
    TerminalLatticeBlocks.basis (var 0) (directCost s τ h r (var 0) z) b.D b.G b.Z
      b.degree (b.auxiliary (scalarAt r z)) (Syn.shift M) (Syn.shift d))

theorem conjugate_columns (N x H Q D M d : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt T x) (scalarAt a.degree x) H Q D)
    (hd : Γ ⊢[PRAAx] le (denominator (scalarAt a.degree x) H Q) D)
    (e : Γ ⊢[PRAAx] exactTraces M d (scalarAt (TerminalTraceGenerator.powers T a.degree) x)
      (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (atInput a x).F M d (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] conjugatesNeeded s P τ h r a g w N x M d) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g)
      (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  refine operator_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hg hd ?_
  unfold operatorNeeded
  simp only [TerminalCorrectedGram.Data.F,atInput] at f
  ipra_enter [hi,hp,bad] with [hm,e,f] using [subst_exactTraces,subst_annihilator,
    subst_scalarAt,TerminalCrossScalar.subst_rows]
  exact of_basis _ _ _ _ _ _ _ _ _ _ _ _ hp hm e f (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms conjugate_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
