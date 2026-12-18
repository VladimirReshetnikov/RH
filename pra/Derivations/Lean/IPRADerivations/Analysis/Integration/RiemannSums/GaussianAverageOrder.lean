import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRealMeans
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianReciprocalSign
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-! # Reading an upper bound on an embedded rational average

Remove the Gaussian embedding and clear the averaging denominator.
The comparison is an inequality between scalar rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianRealMeans

open_ipra
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply add_monotone)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qadd_congr)
open GaussianReciprocalSign (zero_le_of_sign)
open RationalAlgebra (add_congr multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add_guard multiply_guard multiply_monotone)
open RationalDivision (subtract add_zero_right add_subtract_cancel_left)
open RationalGaussianEmbedding (embed embed_multiply embed_add embed_negative)
open RationalGaussianRealPart (real_zero)
open RationalNaturalFractions (unit_weight_cancel)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b G : PTm n}

theorem order_of_positive (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (h : Γ ⊢[PRAAx] positive (qsub (embed b) (embed a))) :
    Γ ⊢[PRAAx] rationalLE a b := by
  have e : Γ ⊢[PRAAx] qsub (embed b) (embed a) ≐ embed (subtract b a) :=
    (qadd_congr (.eqRefl _) (embed_negative _).eqSymm).eqTrans (embed_add _ _).eqSymm
  have hz := zero_le_of_sign _ (positive_congr e h).andE₂
  refine rationalLE_congr ?_ ?_ (add_monotone _ _ _ _ (reflexive a) hz)
  · exact (add_congr (.eqRefl _) real_zero).eqTrans
      ((add_zero_right _).eqTrans (normalize_fixed_point _ ha))
  · have sub : Γ ⊢[PRAAx] fstT (embed (subtract b a)) ≐ subtract b a :=
      (fst_pair _ _).eqTrans (normalize_fixed_point _ (add_guard _ _))
    exact (add_congr (.eqRefl _) sub).eqTrans
      ((add_subtract_cancel_left _ _).eqTrans (normalize_fixed_point _ hb))

theorem average_order (hg : Γ ⊢[PRAAx] le one G) (ha : Γ ⊢[PRAAx] wellFormed a)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (qmul (weight one one G) (embed a)))) :
    Γ ⊢[PRAAx] rationalLE a (natCode (G*b)) := by
  have e := (qmul_congr (unit_weight G hg).eqSymm (.eqRefl (embed a))).eqTrans
    (embed_multiply _ _).eqSymm
  have bound := order_of_positive (multiply_guard _ _) (normalize_well_formed _ one (le_refl one))
    (positive_congr (qsub_congr (embed_natural b).eqSymm e) h)
  refine rationalLE_congr ?_ (natCode_multiply _ _) (multiply_monotone _ _ _ (natCode_nonnegative G) bound)
  exact (multiply_commutative _ _).eqTrans ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
    (unit_weight_cancel _ _ hg ha).eqSymm)

#print axioms order_of_positive
#print axioms average_order

end LeanProofs.IPRA.Analysis.GaussianRealMeans
