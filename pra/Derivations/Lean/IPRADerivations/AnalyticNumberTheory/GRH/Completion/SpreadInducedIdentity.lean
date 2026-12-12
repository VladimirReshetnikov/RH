import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRectangularCompression
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination

/-! Multiplication by an identity table on a rectangular product.
The intermediate product gives canonical Gaussian entries, so no
normalization hypothesis on either factor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData deltaBody delta_body_at sum_delta)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityCells subst_identityRow)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalFiberVandermonde (delta)
open GaussianVandermondeCompletionElimination (delta_symm)
open SpreadMatrixTrace (same row read subst_same)
open SpreadOrthogonalProjector (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_at (I N i j : PTm n) (h : Γ ⊢[PRAAx] identityCells I N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell I i j) ≐ delta i j := by
  have u : Γ ⊢[PRAAx] identityRow I N i := by ipra_elim h at i with [hi] using [identityCells]
  ipra_elim u at j with [hj] using [identityRow]

theorem identity_of_same {A B N : PTm n} (h : Γ ⊢[PRAAx] same A B N N)
    (u : Γ ⊢[PRAAx] identityCells B N) :
    Γ ⊢[PRAAx] identityCells A N := by
  unfold identityCells
  ipra_enter [hi] with [h,u] using [subst_same,subst_identityCells,subst_identityRow]
  unfold identityRow
  ipra_enter [hj] with [hi,h,u] using [subst_same,subst_identityCells]
  exact (recode_congr (read h hi hj)).eqTrans (identity_at _ _ _ _ u hi hj)

private def entries : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem entry_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 entries j (pairT A i) ≐ cell A i j := by
  ipra_eval [entries,subst_cell]

theorem right_at (I A M N i j : PTm n) (h : Γ ⊢[PRAAx] identityCells I N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap A I M N N) i j ≐ recode (cell A i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta entries N j (pairT A i) hj).eqTrans (recode_congr (entry_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody entries) N _ (pairT j (pairT A i)) ?_
  ipra_enter [hk] with [h,hj] using [subst_identityCells,subst_scalarData]
  have e := (identity_at _ _ _ _ h hk hj).eqTrans (delta_symm _ _)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (entry_at _ _ _).eqSymm e).eqTrans
      ((qmul_commutative _ _).eqTrans (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)))

theorem right_product (I A B M N L : PTm n) (h : Γ ⊢[PRAAx] identityCells I L) :
    let C := rightMap A B M N L
    Γ ⊢[PRAAx] same (rightMap C I M L L) C M L := by
  intro C
  unfold same
  ipra_enter [hi] with [h] using [C,subst_identityCells,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,h] using [subst_identityCells,subst_rightMap]
  exact (right_at _ _ _ _ _ _ h hi hj).eqTrans (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj))

theorem left_product (R S A B K M N L : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap R S M K M) M) :
    let C := rightMap A B M N L
    Γ ⊢[PRAAx] same (rightMap R (rightMap S C K M L) M K L) C M L := by
  intro C
  unfold same
  ipra_enter [hi] with [h] using [C,subst_identityCells,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,h] using [subst_identityCells,subst_rightMap]
  exact (left_inverse_map_at _ _ _ _ _ _ _ _ h hi hj).eqTrans
    (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj))

#print axioms right_product
#print axioms left_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction
