import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGaussianTrace

/-! # Installing the Bessel trace on the active axis

On a single-prime axis the real part of each diagonal entry is
prescribed by the character. Keep the imaginary part of the supplied
amplitude, so taking a conjugate does not affect the trace equation.
Away from that axis the entire operator is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus factorRank subst_factorModulus subst_factorRank)
open GaussianMatrixEnergy (realRows withRealDiagonal subst_withRealDiagonal real_diagonal_row)
open RationalMatrixAlgebra (condVal condVal_one condVal_zero subst_condVal)
open RationalMatrixTraceAndProjectors (subst_constantDiagonal)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (groupFactor subst_groupFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f s t a i : PTm n}

def axisValue (side reference : Bool) (q p r k f a i : PTm n) :=
  diagonalValueAt reference (factorModulus side q p) r k f a
    (groupFactor side q p (dimension r k) f i)

ipra_subst axisValue [subst_diagonalValueAt,subst_factorModulus,subst_groupFactor,subst_dimension]

def axisUpdate (side reference : Bool) (A q p r k f s a i : PTm n) :=
  let j := factorRank (!side) q p (dimension r k) f i
  condVal (eqb j zero) (withRealDiagonal A s (axisValue side reference q p r k f a i)) A

ipra_subst axisUpdate [subst_condVal,subst_eqb,subst_factorRank,subst_dimension,
  subst_withRealDiagonal,subst_axisValue]

def axisData (q p r k f s t a : PTm n) :=
  pairT (pairT (pairT q p) (pairT r k)) (pairT (pairT f s) (pairT t a))

ipra_subst axisData []

def axisModel (side reference : Bool) (T : PTm 2) : PTm 2 :=
  let qp := fstT (fstT (var 1))
  let rk := sndT (fstT (var 1))
  let fs := fstT (sndT (var 1))
  let ta := sndT (sndT (var 1))
  axisUpdate side reference (inst2 T (var 0) (fstT ta)) (fstT qp) (sndT qp)
    (fstT rk) (sndT rk) (fstT fs) (sndT fs) (sndT ta) (var 0)

theorem axisModel_at (side reference : Bool) (T : PTm 2) (q p r k f s t a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (axisModel side reference T) i (axisData q p r k f s t a) ≐
      axisUpdate side reference (inst2 T i t) q p r k f s a i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,axisData q p r k f s t a] (axisModel side reference T) ≐ _
  simp only [axisModel,subst_axisUpdate,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [axisData,subst_axisUpdate,subst_inst2]

theorem axisModel_hit (side reference : Bool) (T : PTm 2) (s t a : PTm n)
    (hit : Γ ⊢[PRAAx] factorRank (!side) q p (dimension r k) f i ≐ zero) :
    Γ ⊢[PRAAx] inst2 (axisModel side reference T) i (axisData q p r k f s t a) ≐
      withRealDiagonal (inst2 T i t) s (axisValue side reference q p r k f a i) :=
  (axisModel_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq hit))

theorem axisModel_miss (side reference : Bool) (T : PTm 2) (s t a : PTm n)
    (miss : Γ ⊢[PRAAx] neg (factorRank (!side) q p (dimension r k) f i ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (axisModel side reference T) i (axisData q p r k f s t a) ≐ inst2 T i t :=
  (axisModel_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (condVal_zero (eqb_of_ne miss))

theorem axisModel_diagonal (side reference : Bool) (T : PTm 2) (q p r k f s t a : PTm n) :
    Γ ⊢[PRAAx] diagonalTest side reference (realRows (axisModel side reference T))
      q p r k f s (pairT s (axisData q p r k f s t a)) a := by
  unfold diagonalTest
  ipra_enter [_hi,hit] using [subst_factorRank,subst_dimension,subst_factorModulus,subst_groupFactor,
    subst_diagonalValueAt,subst_constantDiagonal,subst_inst2,subst_axisData]
  exact real_diagonal_row (axisModel_hit side reference T _ _ _ hit)

theorem axisModel_traces (side reference : Bool) (T : PTm 2) (q p r k f s t a : PTm n) :
    Γ ⊢[PRAAx] gaussianTraceTest side reference (axisModel side reference T)
      q p r k f s (axisData q p r k f s t a) a :=
  gaussianTrace_of_diagonal (axisModel_diagonal side reference T q p r k f s t a)

#print axioms axisModel_hit
#print axioms axisModel_miss
#print axioms axisModel_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
