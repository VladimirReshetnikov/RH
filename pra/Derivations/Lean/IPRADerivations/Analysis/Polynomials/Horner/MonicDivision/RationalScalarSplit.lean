import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Splitting a rational coefficient list by a nonzero scalar

Use a declared prefix even when the stored list has a different length.
The two factors have the same prescribed degree bound. Their product
recovers the original value at every Gaussian rational argument. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity)
open GaussianRationalHorner (evaluate hornerF horner_canonical horner_congr_entries qmul)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalArithmetic (multiply)
open RationalConstantMatrix (buffer buffer_evaluation pad_evaluate)
open RationalDivision (reciprocal multiply_reciprocal_right)
open RationalGaussianEmbedding (embed embed_multiply embed_one embed_congr)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialBuffersGaussianEmbedding (scaleBody scale_body_at leftPad)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledPrefix (A m c : PTm n) := sequence scaleBody m (pairT c A)

def scaledBuffer (A m c d : PTm n) := leftPad (scaledPrefix A m c) (monus (succ d) m)

ipra_subst scaledPrefix
ipra_subst scaledBuffer

theorem scaled_prefix_at (A m c i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scaledPrefix A m c) i ≐ multiply c (entry A i) :=
  (sequence_decode scaleBody hi).eqTrans (scale_body_at _ _ _)

theorem prefix_evaluation (A m c z : PTm n) : Γ ⊢[PRAAx]
    evaluate (coefficients (scaledPrefix A m c) m) z ≐ qmul (embed c) (evaluate (scalarRows (rows A m) m) z) := by
  let C := scalarRows (rows A m) m
  have len : Γ ⊢[PRAAx] length C ≐ m := values_length _ _ _
  have h := (scaled_length C (embed c)).eqTrans len
  refine (congrAp3 hornerF (coefficients_length _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ ((congrAp3 hornerF h.eqSymm (.eqRefl _) (.eqRefl _)).eqTrans
      (evaluation_linearity C (embed c) z)))
  refine horner_congr_entries _ _ _ _ _ ?_ (le_refl _)
  ipra_enter [hi] with [len] using [C]
  have j := lt_congr (.eqRefl _) len.eqSymm hi
  refine (coefficient_lookup _ _ _ hi).eqTrans ((embed_congr (scaled_prefix_at _ _ _ _ hi)).eqTrans ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) (read _ _ _ hi).eqSymm).eqTrans
    (scaled_lookup _ _ _ j).eqSymm)

theorem scaled_evaluation (A m c d z : PTm n) (hd : Γ ⊢[PRAAx] le m (succ d)) : Γ ⊢[PRAAx]
    evaluate (coefficients (scaledBuffer A m c d) (succ d)) z ≐
      qmul (embed c) (evaluate (scalarRows (rows A m) m) z) := by
  have size : Γ ⊢[PRAAx] length (scaledPrefix A m c) ≐ m := sequence_length _ _ _
  have width := (eq_add_of_le hd).eqTrans ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) size.eqSymm))
  refine (evaluate_congr (coefficients_congr (.eqRefl _) width) (.eqRefl _)).eqTrans ?_
  exact (pad_evaluate _ _ _).eqTrans ((evaluate_congr (coefficients_congr (.eqRefl _) size) (.eqRefl _)).eqTrans
    (prefix_evaluation _ _ _ _))

theorem split_evaluation (A m c d z : PTm n) (hd : Γ ⊢[PRAAx] le m (succ d))
    (hc : Γ ⊢[PRAAx] nonzero c) : Γ ⊢[PRAAx]
    qmul (evaluate (coefficients (buffer c d) (succ d)) z)
      (evaluate (coefficients (scaledBuffer A m (reciprocal c) d) (succ d)) z) ≐
      evaluate (scalarRows (rows A m) m) z := by
  have e := (embed_multiply c (reciprocal c) (Γ := Γ)).eqSymm.eqTrans
    ((embed_congr (multiply_reciprocal_right _ hc)).eqTrans embed_one)
  exact (qmul_congr (buffer_evaluation _ _ _) (scaled_evaluation _ _ _ _ _ hd)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr e (.eqRefl _)).eqTrans (one_mul_canonical _ (horner_canonical _ _ _))))

#print axioms split_evaluation

end LeanProofs.IPRA.Analysis.RationalScalarRows
