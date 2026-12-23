import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientAction

/-! # The norm of a flat coefficient list

Reading the first column back as singleton rows preserves the action
in the power basis. The determinants use canonical rational codes,
so the norm and its actual denominator survive the conversion. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (embed embed_congr)
open RationalMonicAction (action flat flat_action)
open RationalMonicScalarNorm (norm)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalScalarDeterminantGaussianEmbedding (determinant_well_formed)
open RationalScalarRows (rows shaped)
open RationalSquareComposition (same det_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_of_same_action (F X Y m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (h : Γ ⊢[PRAAx] same (action F X m) (action F Y m) m) :
    Γ ⊢[PRAAx] norm F X m ≐ norm F Y m :=
  canonical_equal_of_embedding _ _ (determinant_well_formed _ _) (determinant_well_formed _ _)
    ((norm_action F X m hm hf hx).eqTrans ((det_same h).eqTrans (norm_action F Y m hm hf hy).eqSymm))

theorem flat_norm_code (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] norm F (rows (flat G m) m) m ≐ norm F G m :=
  norm_of_same_action F _ G m hm hf (shaped _ _) hg (flat_action F G m hm)

theorem flat_norm (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] embed (norm F (rows (flat G m) m) m) ≐ embed (norm F G m) :=
  embed_congr (flat_norm_code F G m hm hf hg)

#print axioms norm_of_same_action
#print axioms flat_norm_code
#print axioms flat_norm

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
