import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSmallTables
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant

/-! # Integrality and multiplication tests for two-by-two Gaussian matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSmallTables

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at matrixProduct product_lookup)
open private cellc from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSmallTables

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integerCells_two {A : PTm n}
    (h00 : Γ ⊢[PRAAx] isIntCell (cell A zero zero))
    (h01 : Γ ⊢[PRAAx] isIntCell (cell A zero one))
    (h10 : Γ ⊢[PRAAx] isIntCell (cell A one zero))
    (h11 : Γ ⊢[PRAAx] isIntCell (cell A one one)) :
    Γ ⊢[PRAAx] integerCells A two := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h00,h01,h10,h11] using [subst_cell,subst_isIntCell]
  ipra_rcases bit_of_lt_two hi as iz | io with [hj, h00, h01, h10, h11]
  · ipra_rcases bit_of_lt_two hj as jz | jo with [iz, h00, h01, h10, h11]
    · exact isIntCell_congr (cellc _ iz jz).eqSymm h00
    · exact isIntCell_congr (cellc _ iz jo).eqSymm h01
  · ipra_rcases bit_of_lt_two hj as jz | jo with [io, h00, h01, h10, h11]
    · exact isIntCell_congr (cellc _ io jz).eqSymm h10
    · exact isIntCell_congr (cellc _ io jo).eqSymm h11

theorem prod_cell2 (A B a b : PTm n) (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] cell (matrixProduct A B two) a b ≐
      qadd (qadd qzero (qmul (cell A a zero) (cell B zero b))) (qmul (cell A a one) (cell B one b)) := by
  refine (product_lookup A B two a b ha hb).eqTrans ?_
  have e0 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody one (scalarData A B a b) ≐
      qadd qzero (qmul (cell A a zero) (cell B zero b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody zero (scalarData A B a b)).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_zero scalarBody _) (scalar_body_at A B a b zero))
  exact (GaussianRationalFiniteSum.sum_succ scalarBody one (scalarData A B a b)).eqTrans
    (qadd_congr e0 (scalar_body_at A B a b one))

#print axioms integerCells_two
#print axioms prod_cell2

end LeanProofs.IPRA.Analysis.GaussianSmallTables
