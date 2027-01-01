import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalWeylCoefficientSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerCopies
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode

/-! # Factoring a family indexed by a class and a generator

Suppose U and BY have the same entries as field values. Then the
coded matrix A ⊗ U is exactly the product of A ⊗ B with the block
copies of Y. Thus a spanning test after compression can be performed
on A ⊗ B when those copies already span. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianRationalFiberVandermonde (table_shape)
open GaussianRationalFullRowInverse (inverse inverse_identity)
open GaussianRationalRightInverseRank (rank_right_map_eq_of_right_inverse)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRightMapCode (table_eq_right_map right_map_compose)
open SpreadColumnBasis (projected)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open TerminalWeylCoefficientSplit (coefficientAgreement agreement_at subst_coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {U B Y b k s : PTm n} (A a c : PTm n)

theorem copies_product_cell {i j : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap B Y b k s) U b s)
    (hi : Γ ⊢[PRAAx] lt i (b*a)) (hj : Γ ⊢[PRAAx] lt j (s*c)) :
    Γ ⊢[PRAAx] cell (kron A U a b c s) i j ≐
      cell (rightMap (kron A B a b c k) (copies Y k s c) (b*a) (k*c) (s*c)) i j := by
  have hs := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hj)
  have hi₁ := outer hb hi
  have hi₂ := inner i hb
  have e := agreement_at _ _ _ _ _ _ h hi₂ (inner j hs)
  ipra_rw [(div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₁] using [subst_cell]
  refine (read_pair A U hi₁ hi₂ hj).eqTrans (Prf.eqTrans ?_ (copies_at A B Y hi₁ hi₂ hj).eqSymm)
  exact (qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) e.eqSymm).eqTrans (qmul_recode_right _ _))

theorem copies_product (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap B Y b k s) U b s) :
    Γ ⊢[PRAAx] kron A U a b c s ≐
      rightMap (kron A B a b c k) (copies Y k s c) (b*a) (k*c) (s*c) := by
  refine table_eq_right_map _ _ _ _ _ _ _ ?_
  change Γ ⊢[PRAAx] sameCells (kron A U a b c s)
    (rightMap (kron A B a b c k) (copies Y k s c) (b*a) (k*c) (s*c)) (b*a) (s*c)
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hb,h] using [subst_kron,subst_rightMap,subst_copies,subst_coefficientAgreement]
  exact copies_product_cell _ _ _ hb h hi hj

theorem copies_rank (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap B Y b k s) U b s)
    (span : Γ ⊢[PRAAx] rank (transpose (copies Y k s c) (k*c) (s*c)) (s*c) (k*c) ≐ k*c) :
    Γ ⊢[PRAAx] rank (kron A U a b c s) (b*a) (s*c) ≐ rank (kron A B a b c k) (b*a) (k*c) := by
  let V := copies Y k s c
  ipra_rw [copies_product A a c hb h] using [subst_rank]
  exact rank_right_map_eq_of_right_inverse _ V (inverse V (k*c) (s*c)) _ _ _
    (table_shape _ _ _ _) (inverse_identity V (k*c) (s*c) span)

theorem compressed_span (Q v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap B Y b k s) U b s)
    (span : Γ ⊢[PRAAx] rank (transpose (copies Y k s c) (k*c) (s*c)) (s*c) (k*c) ≐ k*c)
    (onto : Γ ⊢[PRAAx] rank (rightMap Q (kron A B a b c k) v (b*a) (k*c)) v (k*c) ≐ v) :
    Γ ⊢[PRAAx] rank (transpose (rightMap Q (kron A U a b c s) v (b*a) (s*c)) v (s*c)) (s*c) v ≐ v := by
  ipra_rw [copies_product A a c hb h,← right_map_compose Q (kron A B a b c k) (copies Y k s c) v (b*a) (k*c) (s*c)]
    using [subst_rightMap,subst_rank,subst_transpose]
  exact projected _ _ _ _ _ (right_map_shape _ _ _ _ _) onto span

#print axioms copies_product_cell
#print axioms copies_product
#print axioms copies_rank
#print axioms compressed_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
