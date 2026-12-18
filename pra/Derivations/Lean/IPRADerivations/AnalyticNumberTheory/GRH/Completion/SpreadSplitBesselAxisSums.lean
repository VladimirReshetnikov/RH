import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAxisTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGaussianTrace

/-! # Bessel trace tests as single-factor sums on the ambient space

The trace at the simultaneous rank is the sum of the real kernel
entries indexed by the inverse translate and the original rank.
Only single-factor ranks have to be checked. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus factorRank permutation axisRank axis_lt axis_factors factor_lt
  subst_factorModulus subst_factorRank)
open GaussianMatrixEnergy (ambientKernel subst_ambientKernel compressions orbitArgs subst_orbitArgs
  axisSum subst_axisSum axis_trace trace_on_axis subst_realTrace)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalProjectedEnergy.Regular (pointAction)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (toGroup subst_toGroup groupFactor subst_groupFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side reference : Bool} {q p r k f s a K W i : PTm n}
  {T : PTm 2} {t : PTm n}

def axisSums (side reference : Bool) (K q p r k f s a : PTm n) :=
  let d := dimension (Syn.shift r) (Syn.shift k)
  let m := factorModulus side (Syn.shift q) (Syn.shift p)
  let i := toGroup m d (Syn.shift f) (var 0)
  let x := diagonalValueAt reference m (Syn.shift r) (Syn.shift k) (Syn.shift f) (Syn.shift a) i
  Fm.all (lt (var 0) (Tuple.total m d (Syn.shift f)) ⟶
    rationalEq (multiply (natCode (Syn.shift s)) x)
      (axisSum side (Syn.shift K) (Syn.shift q) (Syn.shift p) d (Syn.shift f) (var 0)))

ipra_subst axisSums [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_factorModulus,subst_toGroup,
  subst_diagonalValueAt,subst_rationalEq,subst_multiply,subst_natCode,subst_axisSum,Tuple.subst_total]

theorem axisSums_at (h : Γ ⊢[PRAAx] axisSums side reference K q p r k f s a)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus side q p) (dimension r k) f)) :
    let m := factorModulus side q p
    let x := diagonalValueAt reference m r k f a (toGroup m (dimension r k) f i)
    Γ ⊢[PRAAx] rationalEq (multiply (natCode s) x) (axisSum side K q p (dimension r k) f i) := by
  intro m x
  ipra_elim h at i with [hi] using [axisSums,subst_dimension,subst_factorModulus,subst_toGroup,
    subst_diagonalValueAt,subst_rationalEq,subst_multiply,subst_natCode,subst_axisSum,Tuple.subst_total]

theorem gaussianTraceTest_at (h : Γ ⊢[PRAAx] gaussianTraceTest side reference T q p r k f s t a)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p (dimension r k) f))
    (hz : Γ ⊢[PRAAx] factorRank (!side) q p (dimension r k) f i ≐ zero) :
    let m := factorModulus side q p
    let x := diagonalValueAt reference m r k f a (groupFactor side q p (dimension r k) f i)
    Γ ⊢[PRAAx] rationalEq (multiply (natCode s) x) (GaussianMatrixEnergy.realTrace (inst2 T i t) s) := by
  intro m x
  ipra_elim h at i with [hi,hz] using [gaussianTraceTest,subst_dimension,subst_factorRank,subst_factorModulus,
    subst_groupFactor,subst_diagonalValueAt,subst_rationalEq,subst_multiply,subst_natCode,subst_realTrace,
    subst_inst2,Simultaneous.subst_total]

theorem gaussianTrace_of_axisSums (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] axisSums side reference
      (ambientKernel W (Simultaneous.total q p (dimension r k) f) s) q p r k f s a) :
    Γ ⊢[PRAAx] gaussianTraceTest side reference (compressions (pointAction (permutation true)))
      q p r k f s (orbitArgs q p (dimension r k) f W s) a := by
  unfold gaussianTraceTest
  ipra_enter [hi,hz] with [hq,hp,h] using [subst_axisSums,subst_ambientKernel,Simultaneous.subst_total,
    subst_factorRank,subst_factorModulus,subst_dimension,subst_groupFactor,subst_diagonalValueAt,
    subst_rationalEq,subst_multiply,subst_natCode,subst_realTrace,subst_inst2,subst_orbitArgs]
  ipra_scope i sh Δ shifting [W,s]
  exact rationalEq_congr (.eqRefl _) (trace_on_axis side W' s' hq hp hi hz).eqSymm
    (axisSums_at h (factor_lt side hq hp hi))

theorem axisSums_of_gaussianTrace (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] gaussianTraceTest side reference (compressions (pointAction (permutation true)))
      q p r k f s (orbitArgs q p (dimension r k) f W s) a) :
    Γ ⊢[PRAAx] axisSums side reference
      (ambientKernel W (Simultaneous.total q p (dimension r k) f) s) q p r k f s a := by
  unfold axisSums
  ipra_enter [hi] with [hq,hp,h] using [subst_gaussianTraceTest,subst_dimension,subst_factorModulus,
    subst_toGroup,subst_diagonalValueAt,subst_rationalEq,subst_multiply,subst_natCode,subst_axisSum,
    subst_ambientKernel,Simultaneous.subst_total,Tuple.subst_total,subst_orbitArgs]
  ipra_scope i sh Δ shifting [W,s]
  have coords := axis_factors side hq hp hi
  have e := gaussianTraceTest_at h (axis_lt side hq hp hi) coords.andE₂
  unfold groupFactor at e
  ipra_rw [coords.andE₁] at e using [subst_toGroup,subst_diagonalValueAt,subst_rationalEq,subst_multiply]
  exact rationalEq_congr (.eqRefl _) (axis_trace side W' s' hq hp hi) e

#print axioms gaussianTrace_of_axisSums
#print axioms axisSums_of_gaussianTrace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
