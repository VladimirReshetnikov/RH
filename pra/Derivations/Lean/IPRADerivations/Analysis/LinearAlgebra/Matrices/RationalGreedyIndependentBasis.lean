import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyWidthBudget

/-! # Independence and dimension of the translated greedy basis -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (orthProjector)
open RationalGreedySubspaceSelection (greedyBlocks_invariant greedyBasis greedyRank
  greedy199Param translateBlockBody)
open RationalDivision (rationalEq_of_eq)
open private inPamb_translateBlock from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

theorem translated_basis_with (U : PTm 2) (G J P A N m s v y j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (sub : Γ ⊢[PRAAx] inside U P A N m s y) :
    let p := greedy199Param G J A m s y
    let q := greedyRank (translateBlockBody U) G N m s p j
    let W := greedyBasis (translateBlockBody U) G N m s p j
    Γ ⊢[PRAAx] le q v ⋏ positivePivots (metricGram G W m q) q ⋏ matEq (matMul P W m m q) W m q := by
  intro p q W
  have fix := inPamb_translateBlock U G J P A N m s y sub
  have inv := greedyBlocks_invariant (translateBlockBody U) G P N m s p j sym piv pr hN fix
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric G W m q sym) inv.andE₁
  exact .andI (ambient_bound G P W m q v sym piv pr (rationalEq_of_eq tr) nz inv.andE₂.andE₁)
    (.andI inv.andE₁ inv.andE₂.andE₁)

theorem translated_basis (U : PTm 2) (G P A N m s v y j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (sub : Γ ⊢[PRAAx] inside U P A N m s y) :
    let p := greedy199Param G (metricGram G A m s) A m s y
    let q := greedyRank (translateBlockBody U) G N m s p j
    let W := greedyBasis (translateBlockBody U) G N m s p j
    Γ ⊢[PRAAx] le q v ⋏ positivePivots (metricGram G W m q) q ⋏ matEq (matMul P W m m q) W m q :=
  translated_basis_with U G (metricGram G A m s) P A N m s v y j sym piv pr tr hN sub

#print axioms translated_basis

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
