import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDegree
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # A nonzero entry in a column before left multiplication

Bounded search finds a nonzero term of the dot product. Its right
factor must be nonzero as a Gaussian rational, even when the input
matrix stores noncanonical codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalNonzeroSummand (firstNonzero first_nonzero_of_sum)
open GaussianRationalPolynomialProductDegree (raw_zero_right)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)

theorem nonzero_right_factor_at {n : ℕ} {Γ : List (Fm PTm n)} {A B b N k i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] neg (recode (cell (rightMap A B b N k) i j) ≐ qzero)) :
    let l := firstNonzero scalarBody N (scalarData A B i j)
    Γ ⊢[PRAAx] lt l N ⋏ neg (recode (cell B l j) ≐ qzero) := by
  intro l
  have read := recode_congr (right_map_cell A B b N k i j hi hj)
  have live : Γ ⊢[PRAAx] neg (sum scalarBody N (scalarData A B i j) ≐ qzero) := by
    refine .impI (nz.wk.impE (read.wk.eqTrans ?_))
    exact (recode_eq _ (sum_canonical _ _ _)).eqTrans .hyp0
  have hit := first_nonzero_of_sum _ _ _ live
  exact .andI hit.andE₁ (.impI (hit.andE₂.wk.impE
    ((scalar_body_at A B i j l).eqTrans (raw_zero_right _ _ .hyp0))))

theorem nonzero_right_factor {M : PRAModel} {z : M.V} {A B b N k i j : PTm 1}
    (hi : lt i b ∈ theory M z) (hj : lt j k ∈ theory M z)
    (nz : neg (recode (cell (rightMap A B b N k) i j) ≐ qzero) ∈ theory M z) :
    ∃ l, lt l N ∈ theory M z ∧ neg (recode (cell B l j) ≐ qzero) ∈ theory M z :=
  ⟨_,mem_and_iff.mp (ipra_fact [hi,hj,nz] => nonzero_right_factor_at hi hj nz)⟩

#print axioms nonzero_right_factor_at
#print axioms nonzero_right_factor

end LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank
