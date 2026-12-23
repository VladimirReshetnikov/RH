import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Core.EvalTactics

/-! # Bounded representatives of rational polynomial entries

Reduce the given polynomial modulo the monic equation, unpack the
single-column output, and left-pad it to any requested width at
least the degree of the modulus. The reduction of this new buffer
is exactly the one computed from the original coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion
  (rowShape subst_rowShape values_lookup row_shape_at monic_length monic_head)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (evaluate_congr reducedRemainder remainder_succ remainder_length remainder_canonical)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalConstantMatrix (pad_evaluate)
open RationalGaussianEmbedding (embed embed_canonical embed_congr)
open RationalMonicConstantRows (constructed)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows scalar_remainder)
open RationalPolynomialBuffersGaussianEmbedding (leftPad)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder remainder_shape width)
open RationalRowSpanGaussianEmbedding (matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_value (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows G m) i ≐ embed (cell G i zero) := by
  have len := row_shape_at _ _ _ i (embedded_row_shape G m zero) hi
  exact (values_lookup _ _ _ _ hi).eqTrans ((singleton_evaluation _ _ len).eqSymm.eqTrans
    ((recode_congr (matrix_lookup G m one i zero hi (le_refl one))).eqTrans
      (recode_eq _ (embed_canonical _))))

def residue (F m X d : PTm n) := remainder (rows F m) (rows X (succ d)) m zero zero d

ipra_subst residue

private theorem residue_input (F m X d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] GaussianPolynomialMonicHornerReduction.input (rows F m) (rows X (succ d)) m zero zero d :=
  .andI hm (.andI (sequence_length _ _ _) (.andI (shaped F m)
    (.andI (sequence_length _ _ _) (shaped _ _))))

theorem residue_shape (F m X d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rowShape (residue F m X d) m zero := by
  have w : Γ ⊢[PRAAx] width zero zero (succ d) ≐ zero :=
    (zero_add _).eqTrans (mul_zero _)
  ipra_rw [← w] using [subst_rowShape,subst_residue]
  exact remainder_shape _ _ _ _ _ _ (residue_input F m X d hm)

theorem representative (F m X d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] scalarRows (residue F m X d) m ≐
      reducedRemainder (polynomial (rows F m) m) (coefficients X (succ d)) m d := by
  have h := residue_input F m X d hm
  refine (scalar_remainder _ _ _ _ h).eqTrans (same_remainders _ _ _ _ (succ d) ?_)
  ipra_enter [hi]
  exact (read _ _ _ hi).eqTrans (coefficient_lookup _ _ _ hi).eqSymm

private def columnBody : PTm 2 := cell (var 1) (var 0) zero

def unpack (R m : PTm n) := sequence columnBody m R

def resize (R m d : PTm n) := leftPad (unpack R m) (monus (succ d) m)

def compress (F m X e d : PTm n) := resize (residue F m X e) m d

ipra_subst unpack
ipra_subst resize
ipra_subst compress

theorem unpack_at (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (unpack R m) i ≐ cell R i zero := by
  refine (sequence_decode columnBody hi).eqTrans ?_
  ipra_eval [columnBody]

theorem unpack_codes (R m : PTm n) :
    Γ ⊢[PRAAx] coefficients (unpack R m) m ≐ scalarRows R m := by
  refine constructed _ _ _ _ m m _ _ (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  unfold RationalMonicConstantRows.coincides
  ipra_enter [hi]
  exact (coefficient_lookup _ _ _ hi).eqTrans
    ((embed_congr (unpack_at _ _ _ hi)).eqTrans (row_value _ _ _ hi).eqSymm)

theorem resize_evaluation (R m d z : PTm n) (hd : Γ ⊢[PRAAx] le m (succ d)) :
    Γ ⊢[PRAAx] evaluate (coefficients (resize R m d) (succ d)) z ≐ evaluate (scalarRows R m) z := by
  have size : Γ ⊢[PRAAx] length (unpack R m) ≐ m := sequence_length _ _ _
  have width := (eq_add_of_le hd).eqTrans ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) size.eqSymm))
  refine (evaluate_congr (coefficients_congr (.eqRefl _) width) (.eqRefl _)).eqTrans ?_
  exact (pad_evaluate _ _ _).eqTrans (evaluate_congr
    ((coefficients_congr (.eqRefl _) size).eqTrans (unpack_codes R m)) (.eqRefl _))

theorem compress_evaluation (F m X e d z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) :
    Γ ⊢[PRAAx] evaluate (coefficients (compress F m X e d) (succ d)) z ≐
      evaluate (reducedRemainder (polynomial (rows F m) m) (coefficients X (succ e)) m e) z :=
  (resize_evaluation _ _ _ _ hd).eqTrans (evaluate_congr (representative _ _ _ _ hm) (.eqRefl _))

/-- Recognize the same reduced code after any evaluation-preserving
change of representation of the computed remainder. -/
theorem same_reduction (T m P e Q d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] length T ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry T zero ≐ GaussianRationalSyntheticDivision.qone)
    (hq : Γ ⊢[PRAAx] length Q ≐ succ d)
    (h : Γ ⊢[PRAAx] .all (evaluate (Syn.shift Q) (var 0) ≐
      evaluate (Syn.shift (reducedRemainder T P m e)) (var 0))) :
    Γ ⊢[PRAAx] reducedRemainder T Q m d ≐ reducedRemainder T P m e := by
  refine constructed GaussianRationalPolynomialBuffers.addBody GaussianRationalPolynomialBuffers.addBody
    _ _ m m _ _ (remainder_succ T Q m d) (remainder_succ T P m e) (.eqRefl _) ?_
  exact RationalConstantRemainder.remainder_of_evaluation T Q _ m d hm ht lead hq
    (remainder_length _ _ _ _) (remainder_canonical _ _ _ _) h

theorem compressed (F m X e d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) :
    Γ ⊢[PRAAx] reducedRemainder (polynomial (rows F m) m) (coefficients (compress F m X e d) (succ d)) m d ≐
      reducedRemainder (polynomial (rows F m) m) (coefficients X (succ e)) m e := by
  refine same_reduction _ _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) (coefficients_length _ _) ?_
  ipra_enter with [hm,hd]
  exact compress_evaluation _ _ _ _ _ _ hm hd

#print axioms residue_shape
#print axioms compressed

end LeanProofs.IPRA.Analysis.RationalScalarRows
