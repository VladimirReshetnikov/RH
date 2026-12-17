import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct

/-!
# Bounding a Gaussian determinant from its entries

Each retained Leibniz word contributes at most the product of the entry
bounds. The number of words is at most the size of the full digit grid.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr bounded_negative qone_bounded bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

theorem sign_bound (m w : PTm n) : Γ ⊢[PRAAx] bounded (signPoint m w) one one :=
  .orE (Foundations.RuntimePermutationWords.parity_cases m w)
    (bound_congr (sign_even m w Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded)
    (bound_congr (sign_odd m w Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ (le_refl _) qone_bounded))

end AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

namespace Analysis.GaussianScalarDeterminant

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (sign_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count count_bound digit_bound)
open LeanProofs.IPRA.Analysis.GaussianCharacteristicFactorBounds (entryBounds entry_bound_at subst_entryBounds)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (bounded_radius_mono_one)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct (uniform_product_bound)
open LeanProofs.IPRA.Analysis.GaussianUniformFiniteSumBound (uniform_sum_bound)

theorem raw_product_bound (A m J w : PTm n) (h : Γ ⊢[PRAAx] entryBounds A m J) :
    Γ ⊢[PRAAx] bounded (rawProduct A m w) (pw J m) one := by
  refine bound_congr (.eqRefl _) (.eqRefl _) (pw_base_one m)
    (uniform_product_bound factorBody m (factorData A m w) J one (le_refl _) ?_)
  ipra_enter [hi] with [h] using [subst_entryBounds,subst_factorData]
  exact bound_congr (factor_body_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (entry_bound_at _ _ _ _ _ h (digit_bound _ _ _ hi) hi)

theorem signed_term_bound (A m J t : PTm n) (h : Γ ⊢[PRAAx] entryBounds A m J) :
    Γ ⊢[PRAAx] bounded (signedTerm A m t) (pw J m) one :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one (sign_bound _ _) (raw_product_bound _ _ _ _ h))

theorem determinant_count_bound (A m J : PTm n) (h : Γ ⊢[PRAAx] entryBounds A m J) :
    Γ ⊢[PRAAx] bounded (scalarDet A m) (count m * pw J m) one := by
  refine bound_congr (scalar_leibniz A m).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound signedBody _ (pairT A m) _ _ (le_refl _) ?_)
  ipra_enter [_ht] with [h] using [subst_entryBounds]
  exact bound_congr (signed_body_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (signed_term_bound _ _ _ _ h)

/-- Entry bound J, order at most M. This includes the empty determinant. -/
theorem determinant_bound (A m M J : PTm n)
    (hm : Γ ⊢[PRAAx] le m M) (h : Γ ⊢[PRAAx] entryBounds A m J) :
    Γ ⊢[PRAAx] bounded (scalarDet A m) (pw (M * J) m) one :=
  bounded_radius_mono_one
    (le_congr (.eqRefl _) (pw_mul_bases M J m).eqSymm
      (mul_le_mul_right _ (le_trans (count_bound m) (pw_le_pw m hm))))
    (determinant_count_bound _ _ _ h)

#print axioms determinant_bound

end Analysis.GaussianScalarDeterminant
end LeanProofs.IPRA
