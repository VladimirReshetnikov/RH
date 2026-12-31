import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConjugatePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaussianNormPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealScalar

/-! # Conjugation of Gaussian multiplication matrices in a star algebra -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalCoupled (imaginary imaginary_action)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep isStarAlg inRegAlg_id inRegAlg_regRep inRegAlg_scale
  inRegAlg_add inRegAlg_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h i : PTm n}

theorem gaussian_conjugates (x y : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hi : Γ ⊢[PRAAx] imaginary E a C h i) :
    let J := regRep E h i
    Γ ⊢[PRAAx] conjugatePair E a C h (gaussian J h x y) (gaussianBar J h x y) := by
  intro J
  have alg := star.andE₁.andE₁
  have re := inRegAlg_scale (natCode x) (inRegAlg_id E a h alg)
  have im := inRegAlg_scale (natCode y) (inRegAlg_regRep E a h i alg)
  refine .andI (inRegAlg_add re im) (.andI (inRegAlg_sub re im) ?_)
  unfold gaussian gaussianBar J
  ipra_mat_expr [(imaginary_action star hi).andE₂]

#print axioms gaussian_conjugates

end LeanProofs.IPRA.Analysis.RationalNormRows
