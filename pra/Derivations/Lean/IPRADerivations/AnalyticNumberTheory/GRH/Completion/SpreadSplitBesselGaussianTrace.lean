import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDiagonalTest

/-! # Bessel traces at the Gaussian dimension

Only the mean real diagonal entry is needed. A constant real
diagonal is also sufficient, regardless of the imaginary entries. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus factorRank subst_factorModulus subst_factorRank)
open GaussianMatrixEnergy (realRows realifiedRows realTrace subst_realTrace realTrace_of_diagonal
  scaled_trace_row)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open SpreadClassPairing (character)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (groupFactor tracesOn subst_groupFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side reference : Bool} {q p r k f s t a : PTm n} {T : PTm 2}

def gaussianTraceTest (side reference : Bool) (T : PTm 2) (q p r k f s t a : PTm n) :=
  let d := dimension (Syn.shift r) (Syn.shift k)
  let m := factorModulus side (Syn.shift q) (Syn.shift p)
  let i := groupFactor side (Syn.shift q) (Syn.shift p) d (Syn.shift f) (var 0)
  let x := diagonalValueAt reference m (Syn.shift r) (Syn.shift k) (Syn.shift f) (Syn.shift a) i
  Fm.all (lt (var 0) (Simultaneous.total (Syn.shift q) (Syn.shift p) d (Syn.shift f)) ⟶
    (factorRank (!side) (Syn.shift q) (Syn.shift p) d (Syn.shift f) (var 0) ≐ zero) ⟶
    rationalEq (multiply (natCode (Syn.shift s)) x)
      (realTrace (inst2 T (var 0) (Syn.shift t)) (Syn.shift s)))

ipra_subst gaussianTraceTest [subst_dimension,subst_factorRank,subst_factorModulus,subst_groupFactor,
  subst_diagonalValueAt,subst_rationalEq,subst_multiply,subst_natCode,subst_realTrace,subst_inst2,
  Simultaneous.subst_total,Syn.subst_shift,Syn.shift_subst]

theorem gaussianTrace_of_diagonal
    (h : Γ ⊢[PRAAx] diagonalTest side reference (realRows T) q p r k f s (pairT s t) a) :
    Γ ⊢[PRAAx] gaussianTraceTest side reference T q p r k f s t a := by
  unfold gaussianTraceTest
  ipra_enter [hi,hit] using [subst_factorRank,subst_dimension,subst_groupFactor,subst_inst2,
    subst_realTrace,subst_rationalEq,subst_multiply,subst_natCode,subst_diagonalValueAt,subst_factorModulus]
  apply realTrace_of_diagonal
  simpa only [Syn.shift,subst_pairT] using (h.allOpen.wk.wk.impE hi).impE hit

theorem gaussian_sampled_traces (hs : Γ ⊢[PRAAx] le one (s*two))
    (h : Γ ⊢[PRAAx] gaussianTraceTest side false T q p r k f s t a) :
    let m := factorModulus side q p
    let u := datum m r k f (s*two) a zero
    Γ ⊢[PRAAx] tracesOn side (realifiedRows T) (scaledReal (character (action zero)))
      q p (dimension r k) f (s*two) (pairT s t) (realData (s*two) (pairT (s*two) u)) := by
  dsimp only
  unfold tracesOn
  ipra_enter [hi,hit] with [hs] using [subst_factorRank,subst_dimension,subst_groupFactor,
    subst_inst2,subst_matTrace,subst_rationalEq,subst_realData,subst_datum,subst_factorModulus]
  ipra_scope i sh Δ shifting [q,p,r,k,f,s,a]
  let m := factorModulus side q' p'
  let j := groupFactor side q' p' (dimension r' k') f' i
  have e := scaled_trace_row ((h.allOpen.wk.wk.impE hi).impE hit)
  exact rationalEq_of_eq ((sample_trace_at zero m r' k' f' (s'*two) a' zero j hs).eqTrans
    ((multiply_congr (.eqRefl _) (congrFst (sampled_value m r' k' f' (s'*two) a' zero j))).eqTrans e))

theorem gaussian_reference_traces
    (h : Γ ⊢[PRAAx] gaussianTraceTest side true T q p r k f s t a) :
    let m := factorModulus side q p
    Γ ⊢[PRAAx] tracesOn side (realifiedRows T) (scaledReal normalizedPhase) q p
      (dimension r k) f (s*two) (pairT s t) (realData (s*two) (Dilation.key m r k f zero)) := by
  dsimp only
  unfold tracesOn
  ipra_enter [hi,hit] using [subst_factorRank,subst_dimension,subst_groupFactor,subst_inst2,subst_matTrace,
    subst_rationalEq,subst_realData,Dilation.subst_key,subst_factorModulus]
  ipra_scope i sh Δ shifting [q,p,r,k,f,s]
  let m := factorModulus side q' p'
  let j := groupFactor side q' p' (dimension r' k') f' i
  have e := scaled_trace_row ((h.allOpen.wk.wk.impE hi).impE hit)
  exact rationalEq_of_eq ((reference_trace_at m r' k' f' (s'*two) zero j).eqTrans e)

#print axioms gaussianTrace_of_diagonal
#print axioms gaussian_sampled_traces
#print axioms gaussian_reference_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
