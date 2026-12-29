import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPieceDelta
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedEntry

/-! # Entries of a scaled trace sum as a finite scalar sum

The reader for a single entry is a product of an ordinary trace
and the indicator for one translated tuple. It also accounts for
discarded codes and singular residues. No action law is needed to
evaluate the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum)
open RationalIntegralProjection (traceWeights subst_traceWeights traceWeights_at)
open RationalMatrixAlgebra (matMul)
open RationalMatrixAverages (weightedEntryBody weightedEntryData subst_weightedEntryData
  weightedEntry_at weighted_entry)
open RationalMatrixTraceAndProjectors (matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m i j k : PTm n}

def residueEntry (F : PTm 2) := weightedEntryBody traceReader (pieceBody F residueReader)

def residueEntryData (V : PTm 2) (p a m d y z W T O s u i j : PTm n) :=
  let M := Tuple.total p m one
  let N := size (pieceModulus p a) m m
  weightedEntryData (traceWeights V O s N u) (pieceData p a m d y z W T (unit p m) M (pairT p m)) i j

ipra_subst residueEntryData [subst_weightedEntryData,subst_traceWeights,subst_size,subst_pieceModulus,
  subst_pieceData,subst_unit,Tuple.subst_total,subst_pairT]

theorem residueEntry_at (F V : PTm 2) (d y z W T O s u : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one))
    (hk : Γ ⊢[PRAAx] lt k (size (pieceModulus p a) m m)) :
    Γ ⊢[PRAAx] inst2 (residueEntry F) k (residueEntryData V p a m d y z W T O s u i j) ≐
      multiply (matTrace (matMul O (inst2 V k u) s s s) s) (pieceDelta F p a m d y z W T k i j) := by
  refine (weightedEntry_at _ _ _ _ _ _ _).eqTrans ?_
  exact multiply_congr ((traceReader_at _ _).eqTrans (traceWeights_at V O s u hk))
    (pieceDelta_at F a d y z W T k hf hi hj)

theorem residueSum_at (F V : PTm 2) (a d y z W T O s u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (residueSum F V p a m d y z W T O s u) i j ≐
      sum (residueEntry F) (size (pieceModulus p a) m m) (residueEntryData V p a m d y z W T O s u i j) :=
  weighted_entry _ _ _ _ _ hi hj

#print axioms residueEntry_at
#print axioms residueSum_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
