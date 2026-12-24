import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDampedComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEulerChain

/-! # A local Euler step from finite sums of damped reciprocals

All cells use the same lists H and W of original reciprocal and damped
weights. Their individual reindexings may differ. No matrix norm or
determinant estimate is required as an input to this step. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (beta damped reindexed)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (boundedRange)
open RationalArgmin (rationalLE rationalEq)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra (matMul)
open RationalPermutationMatrix (eulerFactor fixesAll approximation_of_cells)

def sieveStep (M : PRAModel) (x : M.V) (N m V q : PTm 1) (H W : PTm 2)
    (S T r : PTm 1) (p : PTm 2) (z : PTm 1) : Prop :=
  let L := eulerFactor p r z (damped m (pw two V) q)
  boundedRange p r z ∈ theory M x ∧
    ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
      reindexed M x N m V q H W (cell S i j) (cell T i j) (cell (matMul L S r r r) i j)

variable {M : PRAModel} {x : M.V} {N m V q S T r z K U c : PTm 1} {H W p : PTm 2}

theorem sieveStep.local_factor (data : sieveStep M x N m V q H W S T r p z)
    (hm : le two m ∈ theory M x) (hq : le one q ∈ theory M x)
    (mass : rationalLE (sum H N (var 0)) (fraction U one) ∈ theory M x)
    (weight : rationalLE (sum W N (var 0)) (fraction K one) ∈ theory M x) :
    let D := pw two V
    let u := pw (m*D) (beta D q)
    let v := pw (succ (m*D)) (beta D q)
    (rationalEq (fraction (pw (succ (q*q)) r) (pw (q*q) r)) c ∈ theory M x ∨
      fixesAll p r z ∈ theory M x ∧
      rationalEq (fraction (pw (pred q*v + monus v u) r) (pw (q*v) r)) c ∈ theory M x) →
    localFactor M x S T c r K q U D := by
  intro D u v factor
  obtain ⟨range,cells⟩ := data
  refine ⟨p,z,u,v,range,?_,?_,?_,factor⟩
  · ipra_derive []
    exact pw_one_le (Common.one_le_succ _) _
  · ipra_derive []
    exact pw_le_pw _ (le_succ_self _)
  · refine approximation_of_cells ?_ fun i j hi hj => (cells i j hi hj).compare hm hq mass weight
    ipra_derive [hq]
    exact Common.one_le_mul _ _ (pw_one_le Common.one_le_two V) hq

#print axioms sieveStep.local_factor

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
