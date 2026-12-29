import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedMonomial
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialBuffersGaussianEmbedding

/-! # Monic rational powers of a characteristic polynomial

The degree identity fixes the length of the entire power. Matching
its coefficients after embedding gives the power identity at every
rational argument, in particular at zero and on a translated grid. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialLowPrefix (evaluate_congr)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial polynomial_length
  coefficient_canonical)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open RationalArithmetic (recode)
open RationalGaussianEmbedding (embed scalarOne subst_scalarOne scalarZero embed_zero
  embed_recode embed_canonical)
open RationalNormalForm (normalize_fixed_point)
open RationalPolynomialBuffersGaussianEmbedding (embeddedEntries subst_embeddedEntries
  evaluation_transport)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m C d e z b : PTm n}

def powerPresentation (A m C d e : PTm n) :=
  m ≐ e*d ⋏ length C ≐ succ d ⋏ entry C zero ≐ scalarOne ⋏
  embeddedEntries (RationalPolynomialPowers.power C d e) (polynomial (matrix A m m) m) (succ m)

ipra_subst powerPresentation [subst_length,subst_entry,subst_scalarOne,subst_embeddedEntries,
  RationalPolynomialPowers.subst_power,subst_polynomial,subst_matrix]

theorem power_value (h : Γ ⊢[PRAAx] powerPresentation A m C d e)
    (hb : Γ ⊢[PRAAx] embed (RationalPolynomialGaussianEmbedding.evaluate C z) ≐ b) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix A m m) m) (embed z) ≐ power b e := by
  ipra_obtain ⟨deg,len,_lead,entries⟩ := h
  have n := (RationalPolynomialPowers.power_length (Γ := Γ) C d e).eqTrans (congrSucc deg.eqSymm)
  exact ipra_chain [← evaluation_transport _ _ _ z n (polynomial_length _ _) entries,
    RationalPolynomialPowers.prefix_evaluation_embedding C d e z e len (le_refl e),
    congrAp2 powerF (.eqRefl _) hb]

theorem linear_constant (h : Γ ⊢[PRAAx] powerPresentation A m C one m) :
    Γ ⊢[PRAAx] coeff A m m ≐ RationalScalarPowerGaussianEmbedding.power (recode (entry C one)) m := by
  have b : Γ ⊢[PRAAx] embed (RationalPolynomialGaussianEmbedding.evaluate C scalarZero) ≐
      embed (recode (entry C one)) :=
    ipra_chain [linear_embedded_value _ h.andE₂.andE₁ h.andE₂.andE₂.andE₁,
      qadd_congr embed_zero (.eqRefl _),qzero_add _ (embed_canonical _),← embed_recode _]
  have r : Γ ⊢[PRAAx] evaluate (polynomial (matrix A m m) m) (embed scalarZero) ≐
      entry (polynomial (matrix A m m) m) m :=
    ipra_chain [evaluate_congr embed_zero,GaussianPolynomialLowPrefix.evaluate_zero _ _ (polynomial_length _ _),
      qzero_add _ (coefficient_canonical _ _ _ (le_refl m))]
  have eq := r.eqSymm.eqTrans ((power_value h b).eqTrans
    (RationalScalarPowerGaussianEmbedding.power_embedding _ _).eqSymm)
  exact ipra_chain [congrFst eq,fst_pair _ _,normalize_fixed_point _
    (RationalScalarPowerGaussianEmbedding.power_canonical _ _)]

#print axioms power_value
#print axioms linear_constant

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
