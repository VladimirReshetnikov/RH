import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerPermutation

/-! The determinant with one column replaced, computed by the
same Leibniz scan as the determinant of the identity. The signed
terms form a single spike, without a supplied rank for a pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode recode_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet scalar_leibniz signedBody signedTerm signed_body_at factorBody)
open GaussianScalarIdentityDeterminant (identityRank subst_identityRank identity_rank_bound
  identity_rank_word identity_sign)
open GaussianRationalMonicReconstruction (spikeData subst_spikeData spikeBody spike_body_at
  spike_sum active_on spike_hit spike_miss)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t r : PTm n}

theorem chosen (G j : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (hr : Γ ⊢[PRAAx] r ≐ identityRank N) :
    Γ ⊢[PRAAx] signedTerm (replace G N t j) N r ≐ recode (cell G t j) := by
  have w : Γ ⊢[PRAAx] wordCode N r ≐ GaussianScalarIdentityDeterminant.identityWord N :=
    (Foundations.SequenceComposition.entry_congr (.eqRefl _) hr).eqTrans (identity_rank_word _)
  refine (qmul_congr ((GaussianDeterminantSignTransport.sign_congr (.eqRefl _) w).eqTrans
    (identity_sign _)) ((GaussianRationalFiniteProduct.product_index_congr factorBody (.eqRefl _)
      (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) w))).eqTrans (diagonal _ _ ht))).eqTrans ?_
  exact (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ (recode_canonical _))

theorem term (G j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hr : Γ ⊢[PRAAx] lt r (count N)) :
    Γ ⊢[PRAAx] inst2 signedBody r (pairT (replace G N t j) N) ≐
      inst2 spikeBody r (spikeData (identityRank N) (recode (cell G t j))) := by
  refine (signed_body_at _ _ _).eqTrans (Prf.eqTrans ?_ (spike_body_at _ _ _).eqSymm)
  ipra_rcases eq_or_ne r (identityRank N) as h | h with [ht,hr]
  · exact (chosen _ _ ht h).eqTrans (spike_hit _ _ _ h).eqSymm
  exact (other_term _ _ _ hr h).eqTrans (spike_miss _ _ _ h).eqSymm

theorem determinant (G j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] scalarDet (replace G N t j) N ≐ recode (cell G t j) := by
  refine (scalar_leibniz _ _).eqTrans (Prf.eqTrans ?_
    ((spike_sum (identityRank N) _ (count N) (recode_canonical _)).eqTrans
      (active_on _ _ _ (identity_rank_bound _))))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hr] with [ht] using [subst_count,subst_replace,subst_spikeData,
    subst_identityRank,subst_recode,subst_cell]
  exact term _ _ ht hr

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn
