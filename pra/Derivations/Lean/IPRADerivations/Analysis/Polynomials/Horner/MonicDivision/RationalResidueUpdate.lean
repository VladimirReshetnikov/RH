import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalResidueCoordinates

/-! # Change one coefficient of a polynomial in a scalar product -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalResidueCoordinates

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalCoefficientScaling (qmul_add scaled_length evaluation_linearity)
open GaussianRationalHorner (qzero qadd qmul horner_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open RationalGaussianEmbedding (embed embed_canonical subst_embed)
open RationalPolynomialBuffersGaussianEmbedding (zeros added scaled scaled_embedded_entries
  subst_zeros subst_added subst_scaled)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialGaussianEmbedding (coefficients_length)
open RationalPolynomialProductGaussianEmbedding (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d m i : PTm n}

def insert (B C s d : PTm n) := added B (scaled C s) (succ d)

def accumulate (A B D d : PTm n) := added A (product B D d d) (succ (d+d))

ipra_subst insert [subst_added,subst_scaled]
ipra_subst accumulate [subst_added,subst_product]

theorem scale_value (s z : PTm n) (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] value (scaled C s) d z ≐ qmul (embed s) (value C d z) := by
  have h := scaled_embedded_entries (Γ := Γ) C s
  ipra_rw [hc] at h using [RationalPolynomialBuffersGaussianEmbedding.subst_embeddedEntries,
    GaussianRationalCoefficientScaling.subst_scaled,RationalPolynomialGaussianEmbedding.subst_coefficients]
  exact (RationalPolynomialDot.transport _ _ _ _
    ((scaled_length _ _).eqTrans (coefficients_length _ _)) h).eqTrans (evaluation_linearity _ _ _)

private theorem rearrange (a b c x s : PTm n) :
    Γ ⊢[PRAAx] qadd a (qmul (qadd b (qmul s c)) x) ≐
      qadd (qadd a (qmul b x)) (qmul (qmul c x) s) := by
  have t : Γ ⊢[PRAAx] qmul x (qmul s c) ≐ qmul (qmul c x) s :=
    (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans (qmul_commutative _ _))
  exact (qadd_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (qmul_commutative _ _) t)))).eqTrans
      (qadd_associative _ _ _).eqSymm

theorem update (F A B D s : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] embed (coord F m (accumulate A (insert B C s d) D d) (d+d) i) ≐
      qadd (embed (coord F m (accumulate A B D d) (d+d) i))
        (qmul (embed s) (embed (coord F m (product C D d d) (d+d) i))) := by
  refine linear F hm hi ?_
  ipra_enter with [hc] using [subst_length,subst_insert,subst_accumulate,subst_product,subst_embed]
  refine (RationalPolynomialDot.add _ _ _ _).eqTrans ((qadd_congr (.eqRefl _)
    ((RationalPolynomialDot.mul _ _ _ _ _).eqTrans (qmul_congr
      ((RationalPolynomialDot.add _ _ _ _).eqTrans (qadd_congr (.eqRefl _) (scale_value _ _ hc)))
      (.eqRefl _)))).eqTrans ?_)
  refine (rearrange _ _ _ _ _).eqTrans (qadd_congr ?_
    (qmul_congr (RationalPolynomialDot.mul _ _ _ _ _).eqSymm (.eqRefl _)))
  exact ((RationalPolynomialDot.add _ _ _ _).eqTrans
    (qadd_congr (.eqRefl _) (RationalPolynomialDot.mul _ _ _ _ _))).eqSymm

theorem empty (F A D d : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (coord F m (accumulate A (zeros (succ d)) D d) (d+d) i) ≐
      embed (coord F m A (d+d) i) := by
  refine Prf.eqTrans (linear (s := qzero) (A := A) (B := A) F hm hi ?_) ?_
  · ipra_enter using [subst_accumulate,subst_zeros,GaussianRationalHorner.subst_qzero]
    refine (RationalPolynomialDot.add _ _ _ _).eqTrans (qadd_congr (.eqRefl _) ?_)
    exact (RationalPolynomialDot.mul _ _ _ _ _).eqTrans ((qmul_congr (RationalPolynomialDot.empty _ _)
      (.eqRefl _)).eqTrans ((qmul_zero_left _).eqTrans (qmul_zero_right _).eqSymm))
  · exact (qadd_congr (.eqRefl _) (qmul_zero_left _)).eqTrans (qadd_zero_right _ (embed_canonical _))

#print axioms update
#print axioms empty

end LeanProofs.IPRA.Analysis.RationalResidueCoordinates
