import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEulerAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalScaledList
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEulerApproximation

/-! # Reading the Euler correction from the inverse row

In a permutation action the correction at (i,j) uses just the source
row mapping to i. Each cell has its own list of contributions. Only
the entries of these lists need to be given by arithmetic terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (damped row)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalLE rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (subtract rationalEq_trans rationalEq_of_eq rationalEq_refl
  rationalEq_subtract_congr rationalEq_multiply_congr)
open RationalFiniteSum (sum scaleRows scaleRows_at sum_scaleRows)
open RationalGaussianEmbedding (scalarZero)
open RationalPermutationMatrix (euler_mul_at)
open RationalPermutationSum (permutes)

def cellLists (M : PRAModel) (x : M.V) (S r N : PTm 1) (W : PTm 2)
    (F : PTm 1 → PTm 1 → PTm 2) : Prop :=
  let y := (var 0 : PTm 1)
  ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    rationalEq (cell S i j) (sum (F i j) N y) ∈ theory M x ∧
    ∀ l, lt l N ∈ theory M x →
      (rationalLE scalarZero (inst2 (F i j) l y) ⋏
        rationalLE (inst2 (F i j) l y) (inst2 W l y)) ∈ theory M x

theorem sieveStep.of_cells {M : PRAModel} {x : M.V} {N m V q S T r z : PTm 1}
    {p back H W : PTm 2} {F : PTm 1 → PTm 1 → PTm 2}
    (perm : permutes p back r z ∈ theory M x) (cells : cellLists M x S r N W F)
    (remove : ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
      let y := (var 0 : PTm 1)
      let t := damped m (pw two V) q
      ∃ A, rationalEq (cell T i j) (subtract (cell S i j) (sum A N y)) ∈ theory M x ∧
        ∀ l, lt l N ∈ theory M x →
          row M x m V q (inst2 A l y) (multiply t (inst2 (F (inst2 back i z) j) l y))
            (inst2 H l y) (inst2 W l y)) :
    sieveStep M x N m V q H W S T r p z := by
  refine ⟨ipra_fact [perm] => perm.andE₁, ?_⟩
  intro i j hi hj
  have hs := ipra_fact [perm,hi] => range_at back r z i perm.andE₂.andE₁ hi
  obtain ⟨read,bound⟩ := cells i j hi hj
  obtain ⟨A,removed,rows⟩ := remove i j hi hj
  let G := F (inst2 back i z) j
  let t := damped m (pw two V) q
  refine ⟨F i j,A,scaleRows G t,bound,?_,read,removed,?_⟩
  · intro l hl
    rw [scaleRows_at]
    exact rows l hl
  · ipra_derive [perm,hi,hj,h := (cells _ j hs hj).1]
    refine rationalEq_trans (euler_mul_at S t perm hi hj)
      (rationalEq_subtract_congr (rationalEq_refl _) ?_)
    exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl t) h)
      (rationalEq_of_eq (sum_scaleRows G t N).eqSymm)

#print axioms sieveStep.of_cells

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
