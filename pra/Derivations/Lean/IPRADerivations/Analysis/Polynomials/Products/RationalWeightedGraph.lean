import IPRADerivations.Analysis.Polynomials.Products.RationalFrameWeights

/-! # Local weights after a graph change of basis

An integral right change preserves a common coefficient bound.
The graph basis also accommodates bounds on the individual maps
from the graph coordinates to the coefficient slices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalLocalInversion (integral_scale_at scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open RationalWeightedLocal (subst_weighted subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q A B E W L h m k d : PTm n}

theorem weighted_change_right (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] weightedTail p q A h zero m d)
    (hB : Γ ⊢[PRAAx] integralRect p B m k) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A B h m k d) h zero k d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [hp,src,hB] using [subst_prime,subst_weightedTail,
    subst_integralRect,subst_weighted,subst_entry,subst_cell,subst_changeTable]
  have prod := integralRect_matMul _ _ _ _ _ _ hp (weighted_slice src hu) hB
  have scaled := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) prod
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changeTable_at _ _ _ hi hj hu)
    (integral_scale_at scaled hi hj)

theorem weighted_graph (W L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] weightedTail p q A h zero k d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A (S W L k) h k k d) h zero k d :=
  weighted_change_right hp src (integral_of_integer hp (spec W L k).andE₁)

theorem graph_of_maps (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A (S W L k) h k k d) h zero k d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,_low] with [hp,maps] using [subst_prime,subst_sliceMaps,subst_changeTable,
    subst_S,subst_cell,subst_coefficients]
  exact weighted_change hp maps hi hj

#print axioms weighted_graph
#print axioms graph_of_maps

end LeanProofs.IPRA.Analysis.RationalGraphColumns
