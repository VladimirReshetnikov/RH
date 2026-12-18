import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalProductRatios
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCorrelationCount

/-! # The product of the two reference correlations

The product group size is the normalizing factor. Taking L = b^4
leaves a loss of three against the allowance of nine. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalEnergyComparison (read_product_ratio)
open SpreadDualVolume (dimension)
open SpreadSingular (field simultaneous_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f L : PTm n}

def referenceProduct (q p r k f d e : PTm n) :=
  multiply (referenceCorrelation q r k f d) (referenceCorrelation p r k f e)

theorem reference_product_ratio (d e : PTm n) (hl : Γ ⊢[PRAAx] le one L)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (sq : Γ ⊢[PRAAx] le ((L+one)*f) (pred q)) (sp : Γ ⊢[PRAAx] le ((L+one)*f) (pred p)) :
    let N := Simultaneous.total q p (dimension r k) f
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f d e))
      (natCode (N*(L+num 3))) := by
  intro N
  have qpr := hq.andE₂.andE₂
  have ppr := hp.andE₂.andE₂
  exact rationalLE_congr (.eqRefl _) (natCode_congr (congrMul (simultaneous_total f hq hp).eqSymm (.eqRefl _)))
    (read_product_ratio hl (basisDen_pos _ _ _ _ hq.andE₁) (basisDen_pos _ _ _ _ hp.andE₁)
      (reference_count _ _ _ _ d qpr) (reference_count _ _ _ _ e ppr)
      (basisSum_ratio _ _ _ _ _ qpr sq) (basisSum_ratio _ _ _ _ _ ppr sp))

#print axioms reference_product_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
