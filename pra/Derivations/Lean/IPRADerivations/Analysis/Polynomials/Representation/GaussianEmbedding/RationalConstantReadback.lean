import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! Reading one rational coefficient gives a real constant at every point,
including for lists with arbitrary additional entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialGaussianEmbedding

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalConjugation (point point_embed point_congr)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_one (C z : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalHorner.evaluate (coefficients C one) z ≐ embed (entry C zero) :=
  (singleton_evaluation _ z (coefficients_length C one)).eqSymm.eqTrans
    ((recode_eq _ (coefficient_canonical C one zero (le_refl one))).eqTrans
      (coefficient_lookup C one zero (le_refl one)))

theorem conjugate_one (C y z : PTm n) : Γ ⊢[PRAAx]
    point (GaussianRationalHorner.evaluate (coefficients C one) y) ≐
      GaussianRationalHorner.evaluate (coefficients C one) z :=
  (point_congr (read_one C y)).eqTrans ((point_embed _).eqTrans (read_one C z).eqSymm)

#print axioms conjugate_one

end LeanProofs.IPRA.Analysis.RationalPolynomialGaussianEmbedding
