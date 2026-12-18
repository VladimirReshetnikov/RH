import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPermutationTrace
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleAxisSection

/-! # Translated diagonal sums on each axis of the product action -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation args axisRank axis_restore axis_lt factorRank factorModulus permutes_ranks
  subst_axisRank)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalPermutationMatrix (translatedSum subst_translatedSum)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i : PTm n}

def orbitArgs (q p d f W s : PTm n) :=
  let N := Simultaneous.total q p d f
  orbitData (identityMat N) W N s (pairT N (args q p d f))

def axisSum (side : Bool) (K q p d f i : PTm n) :=
  translatedSum (permutation true) K (Simultaneous.total q p d f)
    (pairT (axisRank side q p d f i) (args q p d f))

ipra_subst orbitArgs [subst_orbitData,subst_identityMat,Simultaneous.subst_total,Simultaneous.subst_args]
ipra_subst axisSum [subst_translatedSum,Simultaneous.subst_total,subst_axisRank,Simultaneous.subst_args]

theorem axis_trace (side : Bool) (W s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus side q p) d f)) :
    let N := Simultaneous.total q p d f
    let A := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] realTrace (inst2 A (axisRank side q p d f i) (orbitArgs q p d f W s)) s ≐
      axisSum side (ambientKernel W N s) q p d f i :=
  point_trace W s (permutes_ranks hq hp (axis_lt side hq hp hi)).andE₂.andE₁

theorem trace_on_axis (side : Bool) (W s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hz : Γ ⊢[PRAAx] factorRank (!side) q p d f i ≐ zero) :
    let N := Simultaneous.total q p d f
    let A := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] realTrace (inst2 A i (orbitArgs q p d f W s)) s ≐
      axisSum side (ambientKernel W N s) q p d f (factorRank side q p d f i) := by
  intro N A
  unfold axisSum
  ipra_rw [axis_restore side hq hp hi hz] using [subst_translatedSum]
  exact point_trace W s (permutes_ranks hq hp hi).andE₂.andE₁

#print axioms axis_trace
#print axioms trace_on_axis

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
