import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontFactors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingReal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingVectorGram

/-! # A flag vector and its common-row extension have the same Gram matrix -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (canonical_congr)
open SpreadCodedMatrixAlgebra (canonicalCells canonicalRow)
open SpreadMatrixTrace (same row right_map_code)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d : PTm n}

namespace GaussianFillingAction

theorem vector_canonical (D W d : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (vector D W d) (retainedFillingCount D d) one := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_vector,subst_retainedFillingCount,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell,GaussianRationalHorner.subst_canonical]
  exact canonical_congr (vector_at _ _ _ hi) (value_canonical _ _ _ _ _)

#print axioms vector_canonical

end GaussianFillingAction

namespace GaussianFillingBranch

open GaussianFillingAction (vector vector_gram_at subst_vector columns initialFilling subst_value)

theorem front_gram (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] gram (vector D (frontInputs A W d) d) (retainedFillingCount D d) one ≐
      gram (vector A W d) (retainedFillingCount A d) one := by
  have x := vector_gram_at (frontInputs A W d) hd
  have y := vector_gram_at W ha
  ipra_rw [id] at x using [subst_value]
  ipra_rw [ia] at y using [subst_value]
  have eq := x.eqTrans ((front_value W b r drop).eqTrans y.eqSymm)
  apply right_map_code
  unfold same row
  ipra_enter [hi,hj] with [eq] using [subst_cell,subst_gram,subst_retainedFillingCount,subst_vector,
    subst_frontInputs,GaussianRationalRightMapRank.subst_rightMap,SpreadOrthogonalProjector.subst_adjoint]
  ipra_rw [Order.eq_zero_of_lt_one hi,Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact eq

#print axioms front_gram

end GaussianFillingBranch

end LeanProofs.IPRA.Analysis
