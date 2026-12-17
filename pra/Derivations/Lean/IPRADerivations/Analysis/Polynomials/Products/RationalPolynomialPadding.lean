import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot

/-! # Padding rational polynomial matrices

Multiplication by the constant one raises the declared degree bound
from d to d + d while preserving all Gaussian evaluations. No length
hypotheses on the stored coefficient lists are required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialPadding

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (evaluatedTable evaluated_lookup)
open RationalConstantMatrix (buffer buffer_evaluation)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable table_cell)
open RationalPolynomialDot (value)
open RationalPolynomialProductGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widen (C d : PTm n) := product C (buffer scalarOne d) d d

def padBody : PTm 3 := widen (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def pad (P d h k : PTm n) := table padBody h k (pairT P d)

ipra_subst widen
ipra_subst pad

theorem widened (C d z : PTm n) :
    Γ ⊢[PRAAx] value (widen C d) (d+d) z ≐ value C d z := by
  have u := (buffer_evaluation (Γ := Γ) scalarOne d z).eqTrans embed_one
  exact (RationalPolynomialDot.mul C (buffer scalarOne d) d d z).eqTrans
    ((qmul_congr (.eqRefl _) u).eqTrans (qmul_one_right _ (horner_canonical _ _ _)))

theorem pad_cell (A d h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (pad A d h k) i j ≐ widen (cell A i j) d := by
  refine (table_lookup padBody h k (pairT A d) i j hi hj).eqTrans ?_
  ipra_eval [padBody]

theorem padded (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (pad P d h k) i j) (d+d) z ≐ value (cell P i j) d z :=
  (RationalPolynomialDot.congr (pad_cell P d h k i j hi hj)).eqTrans (widened _ _ _)

theorem read_basis (A k d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable A k d) k z) i j ≐ value (cell A i j) d z :=
  (evaluated_lookup _ _ _ _ _ hi hj).eqTrans (evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _))

#print axioms pad_cell
#print axioms padded
#print axioms read_basis

end LeanProofs.IPRA.Analysis.RationalPolynomialPadding
