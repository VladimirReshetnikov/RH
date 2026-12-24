import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedPrefix
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalColumnGapTest
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RankedEulerWeight

/-! # Initial column comparison for the Euler weight bound

For each row compare column j with column zero using ordinary reciprocal
sums over the same ordered list. The subsets may differ. Finite Abel
comparison supplies the damped column hypothesis of `ranked_weight`
with no increase in Z. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted restricted descending)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianPolynomialDeterminantTerms (cell)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalArgmin (rationalEq rationalLE)
open RationalColumnDifference (gaps gaps_of_cells)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalTwoSidedGap (gap)

def harmonicColumns (M : PRAModel) (x : M.V) (S r Z m D E : PTm 1) (u : PTm 2) : Prop :=
  let y := (var 0 : PTm 1)
  ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    ∃ P Q A B, restricted M x m D E u P A ∧ restricted M x m D E u Q B ∧
      rationalEq (cell S i j) (sum A E y) ∈ theory M x ∧
      rationalEq (cell S i zero) (sum B E y) ∈ theory M x ∧
      ∀ k, le k E ∈ theory M x →
        gap (sum P k y) (sum Q k y) (fraction Z one) ∈ theory M x

theorem harmonicColumns.gaps {M : PRAModel} {x : M.V} {S r Z m D E : PTm 1} {u : PTm 2}
    (data : harmonicColumns M x S r Z m D E u) (order : sorted M x u E) :
    gaps S r r Z ∈ theory M x := by
  have hz : rationalLE scalarZero (fraction Z one) ∈ theory M x := by
    ipra_derive []
    exact fraction_order zero one Z one (le_refl _) (le_refl _) (by ipra_le!)
  apply gaps_of_cells
  intro i j hi hj
  obtain ⟨P,Q,A,B,pa,qb,ha,hb,cap⟩ := data i j hi hj
  have h := RationalAbel.comparison hz (descending m D order) pa.weighted qb.weighted cap
  ipra_derive [h,ha,hb]
  exact RationalOrderLaws.rationalLE_of_rationalEq_left
    (RationalAbsoluteProduct.abs_congr (RationalDivision.rationalEq_subtract_congr ha hb)).eqSymm h

#print axioms harmonicColumns.gaps

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
