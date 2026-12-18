import IPRADerivations.Analysis.Polynomials.Evaluation.RationalCoefficientSearch

/-! A nonzero evaluation at any Gaussian rational point certifies the
coefficient selected by the rational prefix scan. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoefficientSearch

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero evaluate hornerF horner_congr_entries)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup zeros_prefix)
open RationalGaussianEmbedding (embed)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P m z : PTm n}

theorem evaluation_of_miss (z : PTm n) (h : Γ ⊢[PRAAx] index P m ≐ m) :
    Γ ⊢[PRAAx] evaluate (coefficients P m) z ≐ qzero := by
  refine (congrAp3 hornerF (coefficients_length P m) (.eqRefl _) (.eqRefl z)).eqTrans
    ((horner_congr_entries (coefficients P m) (zeros m) z m m ?_ (le_refl _)).eqTrans
      (zeros_prefix m z m (le_refl _)))
  ipra_enter [hi] with [h] using [subst_index,subst_coefficients]
  exact (coefficient_lookup _ _ _ hi).eqTrans
    ((zero_before (lt_congr (.eqRefl _) h.eqSymm hi)).eqTrans (zeros_lookup _ _ hi).eqSymm)

theorem selected_of_evaluation (h : Γ ⊢[PRAAx] neg (evaluate (coefficients P m) z ≐ qzero)) :
    Γ ⊢[PRAAx] lt (index P m) m ⋏ neg (embed (entry P (index P m)) ≐ qzero) := by
  ipra_cases (lt_or_eq_of_le (index_le P m)) as [hit,miss] with [h]
  · exact .andI hit (nonzero_at_index hit)
  · exact .botE _ (h.impE (evaluation_of_miss z miss))

#print axioms selected_of_evaluation

end LeanProofs.IPRA.Analysis.RationalCoefficientSearch
