import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedBasis
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals

/-! Cell formulas for the Gaussian embedding of a padded basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPaddedBasis

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetCoproducts (monus_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open RationalGaussianEmbedding (embed embed_congr embed_one embed_zero subst_embed)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X r v i j : PTm n}

theorem embedded_bottom (B : PTm n) (hi : Γ ⊢[PRAAx] lt i (X+v)) (hx : Γ ⊢[PRAAx] le X i)
    (hj : Γ ⊢[PRAAx] lt j r) (hr : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] embed (cell (completed B X r v) i j) ≐ qzero := by
  ipra_rw [eq_add_of_le hx] using [subst_embed,subst_cell]
  exact (embed_congr (bottom B X (monus_lt hx hi) hj hr)).eqTrans embed_zero

theorem embedded_auxiliary (B : PTm n) (hi : Γ ⊢[PRAAx] lt i (X+v)) (hj : Γ ⊢[PRAAx] lt j v)
    (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] embed (cell (completed B X r v) i j) ≐ delta i (X+j) := by
  refine (embed_congr (auxiliary B hi hj h)).eqTrans ?_
  ipra_cases eq_or_ne i (X+j) as [eq,ne]
  · exact (embed_congr (condVal_one (isEq_of_eq eq))).eqTrans
      (embed_one.eqTrans (delta_equal _ _ eq).eqSymm)
  · exact (embed_congr (condVal_zero (isEq_of_ne ne))).eqTrans
      (embed_zero.eqTrans (delta_unequal _ _ ne).eqSymm)

#print axioms embedded_bottom
#print axioms embedded_auxiliary

end LeanProofs.IPRA.Analysis.RationalPaddedBasis
