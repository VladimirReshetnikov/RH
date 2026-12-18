import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDomain
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicReadback
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-! Modulo a monic polynomial of degree one, multiplication of reduced
polynomials is multiplication of their constant coefficients. The action
matrix has one cell, so no choice of a root is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalMonicDomain

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open GaussianRationalFiniteRoots (product_zero_reflect)
open GaussianRationalHorner (qmul qzero subst_qzero qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalGaussianEmbedding (embed embed_canonical subst_embed)
open RationalMonicAction (action)
open RationalMonicKernel (zeroAt subst_zeroAt at_cell)
open RationalMonicReadback (first_cell)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalSquareComposition (get)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H : PTm n}

theorem zeroAt_one (e : Γ ⊢[PRAAx] embed (cell G zero zero) ≐ qzero) :
    Γ ⊢[PRAAx] zeroAt G one := by
  unfold zeroAt
  ipra_enter [hi] with [e] using [subst_embed,subst_cell,subst_qzero]
  have eq := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  ipra_rw [eq] using [subst_embed,subst_cell]
  exact e

theorem action_one (F G : PTm n) :
    Γ ⊢[PRAAx] cell (action F G one) zero zero ≐ embed (cell G zero zero) := by
  have hi := slot_range (Γ := Γ) one zero (le_refl one)
  have e := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  exact (cell_congr (.eqRefl _) e.eqSymm (.eqRefl _)).eqTrans
    (first_cell F G one zero (le_refl one))

theorem product_one (G H : PTm n) (len : Γ ⊢[PRAAx] length F ≐ one)
    (hf : Γ ⊢[PRAAx] rowShape F one zero) :
    Γ ⊢[PRAAx] embed (cell (productRemainder F G H one) zero zero) ≐
      qmul (embed (cell G zero zero)) (embed (cell H zero zero)) := by
  let A := action F G one
  let B := action F H one
  have a := RationalMonicAction.product F G H one (le_refl _) len hf
  refine (action_one F _).eqSymm.eqTrans ((get a (le_refl one) (le_refl one)).eqTrans ?_)
  refine (right_map_cell A B one one one zero zero (le_refl one) (le_refl one)).eqTrans ?_
  exact GaussianRationalFiniteSum.sum_singleton scalarBody (scalarData A B zero zero)
    ((scalar_body_at A B zero zero zero).eqTrans (qmul_congr (action_one F G) (action_one F H)))
    (qmul_canonical _ _)

theorem linear_factors (len : Γ ⊢[PRAAx] length F ≐ one)
    (hf : Γ ⊢[PRAAx] rowShape F one zero)
    (z : Γ ⊢[PRAAx] zeroAt (productRemainder F G H one) one) :
    Γ ⊢[PRAAx] zeroAt G one ⋎ zeroAt H one := by
  have h := (product_one G H len hf).eqSymm.eqTrans (at_cell _ one zero z (le_refl one))
  ipra_cases eq_or_ne (embed (cell G zero zero)) qzero as [e,ne] with [h]
  · exact .orI₁ (zeroAt_one e)
  exact .orI₂ (zeroAt_one (product_zero_reflect _ _ (embed_canonical _) (embed_canonical _) ne h))

theorem linear_domain (len : Γ ⊢[PRAAx] length F ≐ one)
    (hf : Γ ⊢[PRAAx] rowShape F one zero) :
    Γ ⊢[PRAAx] domain F one := by
  unfold domain row
  ipra_enter [_hg,_hh,h] with [len,hf] using [subst_length,subst_rowShape,subst_productRemainder,subst_zeroAt]
  exact linear_factors len hf h

#print axioms linear_domain

end LeanProofs.IPRA.Analysis.RationalMonicDomain
