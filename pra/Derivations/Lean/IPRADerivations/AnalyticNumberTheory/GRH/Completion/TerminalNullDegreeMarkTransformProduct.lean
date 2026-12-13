import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransform

/-! Below the cutoff the coefficient of a product of transformed inputs
is the weighted coefficient of the original rational product. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qadd_congr)
open RationalGaussianEmbedding (embed subst_embed embed_zero embed_multiply embed_add)
open RationalGaussianRealPart (embed_congr)
open RationalPolynomialProductGaussianEmbedding (contribution contribution_inside contribution_outside
  coefficient subst_coefficient coefficient_zero coefficient_succ product subst_product product_lookup)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside)
open TerminalJetExponential (multiply_zero_right)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transform_contribution (P Q A B J K d U w e i : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P J d U) (hq : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (ha : Γ ⊢[PRAAx] weightedEntries P A J d U w) (hb : Γ ⊢[PRAAx] weightedEntries Q B K d U w)
    (he : Γ ⊢[PRAAx] lt e (cutoff d U)) (hi : Γ ⊢[PRAAx] lt i (succ J)) :
    Γ ⊢[PRAAx] qmul (weight d U w e) (embed (contribution P Q K e i)) ≐
      GaussianRationalPolynomialProduct.contribution A B K e i := by
  ipra_cases (lt_or_le e i) as [out,inside] with [ha,hb,hp,hq,hi,he]
  · refine (qmul_congr (.eqRefl _) ((embed_congr (contribution_outside _ _ _ _ _ out)).eqTrans
      embed_zero)).eqTrans ?_
    exact (qmul_zero_right _).eqTrans (GaussianRationalPolynomialProduct.contribution_outside _ _ _ _ _ out).eqSymm
  refine (qmul_congr (.eqRefl _) (embed_congr (contribution_inside _ _ _ _ _ inside))).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalPolynomialProduct.contribution_inside _ _ _ _ _ inside).eqSymm)
  ipra_cases (lt_or_le (monus e i) (succ K)) as [ok,big] with [ha,hb,hp,hq,hi,he,inside]
  · refine (qmul_congr (.eqRefl _) ((embed_congr (multiply_congr (.eqRefl _)
      (padded_inside _ _ _ ok))).eqTrans (embed_multiply _ _))).eqTrans ?_
    have eq := eq_add_of_le inside
    refine (qmul_congr (MonomialValue.monomial_congr (congrAp2 remF eq (.eqRefl _))) (.eqRefl _)).eqTrans ?_
    refine (weighted_entry_mul _ _ _ _ _ _ _ _ _ hp hq hi ok (lt_congr eq (.eqRefl _) he)).eqTrans ?_
    exact qmul_congr (weighted_entry _ _ _ _ _ _ _ ha hi (lt_of_le_of_lt inside he))
      ((weighted_entry _ _ _ _ _ _ _ hb ok (lt_of_le_of_lt (Common.monus_le_self _ _) he)).eqTrans
        (GaussianRationalLinearProduct.padded_inside _ _ _ ok).eqSymm)
  · refine (qmul_congr (.eqRefl _) ((embed_congr ((multiply_congr (.eqRefl _)
      (padded_outside _ _ _ big)).eqTrans (multiply_zero_right _))).eqTrans embed_zero)).eqTrans ?_
    exact (qmul_zero_right _).eqTrans ((qmul_congr (.eqRefl _)
      (GaussianRationalLinearProduct.padded_outside _ _ _ big)).eqTrans (qmul_zero_right _)).eqSymm

theorem transform_coefficient (P Q A B J K d U w e t : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P J d U) (hq : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (ha : Γ ⊢[PRAAx] weightedEntries P A J d U w) (hb : Γ ⊢[PRAAx] weightedEntries Q B K d U w)
    (he : Γ ⊢[PRAAx] lt e (cutoff d U)) (ht : Γ ⊢[PRAAx] le t (succ J)) :
    Γ ⊢[PRAAx] qmul (weight d U w e) (embed (coefficient P Q K t e)) ≐
      GaussianRationalPolynomialProduct.coefficient A B K t e := by
  ipra_induct_upto t using [subst_qmul,subst_weight,subst_embed,subst_coefficient,
    GaussianRationalPolynomialProduct.subst_coefficient]
  · refine (qmul_congr (.eqRefl _) ((embed_congr (coefficient_zero _ _ _ _)).eqTrans embed_zero)).eqTrans ?_
    exact (qmul_zero_right _).eqTrans (GaussianRationalPolynomialProduct.coefficient_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hp,hq,ha,hb,he,ht] using [subst_qmul,subst_weight,subst_embed,
      subst_coefficient,GaussianRationalPolynomialProduct.subst_coefficient,subst_cutoff,
      subst_weightedEntries,subst_rationalSupport]
    refine (qmul_congr (.eqRefl _) ((embed_congr (coefficient_succ _ _ _ _ _)).eqTrans
      (embed_add _ _))).eqTrans ?_
    refine (qmul_add _ _ _).eqTrans (Prf.eqTrans ?_ (GaussianRationalPolynomialProduct.coefficient_succ _ _ _ _ _).eqSymm)
    exact qadd_congr ih (transform_contribution _ _ _ _ _ _ _ _ _ _ _ hp hq ha hb he (le_trans hi ht))

theorem transform_product (P Q A B J K d U w : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P J d U) (hq : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (ha : Γ ⊢[PRAAx] weightedEntries P A J d U w) (hb : Γ ⊢[PRAAx] weightedEntries Q B K d U w) :
    Γ ⊢[PRAAx] weightedEntries (product P Q J K)
      (GaussianRationalPolynomialProduct.product A B J K) (J+K) d U w := by
  unfold weightedEntries
  ipra_enter [hi,he] with [ha,hb,hp,hq] using [subst_weightedEntries,subst_rationalSupport,
    subst_cutoff,subst_entry,subst_weightedEntry,subst_product,GaussianRationalPolynomialProduct.subst_product]
  have bound := Common.le_of_lt_succ hi
  refine (qmul_congr (.eqRefl _) (embed_congr (product_lookup _ _ _ _ _ bound))).eqTrans ?_
  exact (transform_coefficient _ _ _ _ _ _ _ _ _ _ _ hp hq ha hb he (le_refl _)).eqTrans
    (GaussianRationalPolynomialProduct.product_lookup _ _ _ _ _ bound).eqSymm

#print axioms transform_contribution
#print axioms transform_coefficient
#print axioms transform_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
