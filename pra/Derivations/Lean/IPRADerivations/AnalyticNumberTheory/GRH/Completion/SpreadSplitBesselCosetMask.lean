import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianClassSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCutKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselPattern
import IPRADerivations.Combinatorics.WeightedTests.MatrixSamplePattern

/-! # Select the first R cosets of the two retained subgroups

The split block patterns are transitive. Consequently the coset
enumeration applies and its initial intervals define orthogonal
restrictions of the reference average. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedClasses (uniform prefixTest)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianMatrixEnergy (coset_weights cut_fibers)
open RationalCoordinateProjection (cut cut_orthogonal sign_indicator)
open RationalMatrixAlgebra (identityMat)
open RationalMetricTraceInequalities (orthProjector)
open Simultaneous hiding keep
open SpreadDualVolume (dimension)
open SpreadSingular (field)
open Rows (keep params mask_pattern)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n}

theorem coset_uniform (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (r k f : PTm n) :
    let d := dimension r k
    let h := Samples.length keep q p d f (params q r k f) (params p r k f)
    Γ ⊢[PRAAx] uniform (Samples.relation keep) (Samples.place keep) (Samples.slot keep)
      (Simultaneous.total q p d f) h (Rows.data q p r k f) :=
  Samples.fixed_uniform f hq hp (mask_pattern r k) (mask_pattern r k)

theorem coset_invariant (R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (r k f : PTm n) :
    let N := Simultaneous.total q p (dimension r k) f
    let t := BoundedClasses.data N R (Rows.data q p r k f)
    Γ ⊢[PRAAx] invariantSelection (prefixTest (Samples.relation keep)) q p r k f t :=
  coset_weights R hq hp (coset_uniform hq hp r k f).andE₁

theorem coset_orthogonal (R : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    let N := Simultaneous.total q p (dimension r k) f
    let t := BoundedClasses.data N R (Rows.data q p r k f)
    let w := prefixTest (Samples.relation keep)
    Γ ⊢[PRAAx] orthProjector (identityMat N) (cut (sgB w) (averageKernel q p r k f) N t) N :=
  cut_orthogonal (average_orthogonal hq hp hr hf) (sign_indicator _ _ _)
    (cut_fibers hq.andE₁ hp.andE₁ (coset_invariant R hq.andE₁ hp.andE₁ r k f)
      (average_support f hq hp))

#print axioms coset_uniform
#print axioms coset_invariant
#print axioms coset_orthogonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
