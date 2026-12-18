import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourcePivots

/-! # A single prime quantifier for a fixed list of source columns

Only the row frame is allowed to depend on the prime. In particular
the matrix and its column count are outside the binder. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RepeatedTables (subst_repeatEach)
open Primes (prime)
open Fermat (subst_prime)
open RationalBlockProjection (subst_rotations)
open RationalCyclicAction (subst_pivotBasis subst_pivotCount)
open RationalMatrixAlgebra (integralRect matMul subst_integralRect subst_matMul)
open SourceCoefficientReductionCellDiagram (subst_cellDiagram)
open TerminalReferenceGram (subst_count)
open TerminalSourceFamilyTable (subst_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c k f h a z B s : PTm n}

ipra_subst scalarMoves [subst_rotations,subst_count,subst_cellDiagram,subst_columns]
ipra_subst scalarBasis [subst_sumBasis,subst_repeatEach]
ipra_subst scalarTest [subst_sumTest,subst_repeatEach]
ipra_subst unitBasis [subst_scalarBasis,subst_unitClasses,subst_unitFactors]
ipra_subst unitTest [subst_scalarTest,subst_fillingPartners,subst_determinantPartners,
  subst_unitClasses,subst_unitFactors]
ipra_subst shortBasis [subst_pivotBasis,subst_sumMetric,subst_scalarMoves,subst_unitBasis]
ipra_subst shortRank [subst_pivotCount,subst_sumMetric,subst_scalarMoves,subst_unitBasis]

def simultaneous (S q c k f z B s V r : PTm n) :=
  let F := unitTest (var 0) (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift k)
    (Syn.shift f) (Syn.shift z) (Syn.shift B)
  Fm.all (prime (var 0) ⟶ integralRect (var 0)
    (matMul F (Syn.shift V) (Syn.shift s) (Syn.shift s) (Syn.shift r)) (Syn.shift s) (Syn.shift r))

ipra_subst simultaneous [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_integralRect,
  subst_matMul,subst_unitTest]

theorem short_simultaneous (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    Γ ⊢[PRAAx] simultaneous S q c k f z B s (shortBasis S q c k f z B s)
      (shortRank S q c k f z B s) := by
  unfold simultaneous
  ipra_enter [hp] with [data] using [subst_sourceConditions,subst_shortBasis,subst_shortRank]
  exact short_basis_test hp data

#print axioms short_simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
