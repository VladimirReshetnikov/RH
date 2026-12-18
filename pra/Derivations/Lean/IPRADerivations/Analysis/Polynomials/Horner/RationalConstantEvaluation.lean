import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot
import IPRADerivations.Core.EvalTactics

/-! Store a rational constant as a polynomial of the same width
as the field generator. Its Horner value is the desired scalar
at every argument, including the finite root approximations. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (hornerF horner_congr_entries horner_zero horner_succ)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr qzero_add)
open RationalGaussianEmbedding (embed embed_congr embed_canonical)
open RationalPolynomialBuffersGaussianEmbedding (leftPad subst_leftPad pad_embedding)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients coefficients_length coefficient_lookup)
open GaussianRationalHorner (evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (P m z : PTm n) := evaluate (coefficients P m) z

ipra_subst value [GaussianRationalHorner.subst_evaluate,subst_coefficients]

def constantRow (a m : PTm n) := leftPad (singleton a) (pred m)

ipra_subst constantRow [subst_leftPad,GaussianRationalMonicReduction.subst_singleton]

theorem append_zeros (C t z : PTm n) :
    Γ ⊢[PRAAx] value (leftPad C t) (t+length C) z ≐ value C (length C) z := by
  let M := t+length C
  let A := RationalPolynomialGaussianEmbedding.coefficients (leftPad C t) M
  let B := RationalPolynomialGaussianEmbedding.coefficients C (length C)
  let P := GaussianRationalPolynomialBuffers.leftPad B t
  have h : Γ ⊢[PRAAx] length P ≐ M :=
    (GaussianRationalPolynomialBuffers.pad_length _ _).eqTrans (congrAdd (.eqRefl t) (coefficients_length _ _))
  refine (congrAp3 hornerF (coefficients_length _ _) (.eqRefl A) (.eqRefl z)).eqTrans
    ((horner_congr_entries A P z M M ?_ (le_refl _)).eqTrans
      ((congrAp3 hornerF h.eqSymm (.eqRefl P) (.eqRefl z)).eqTrans
        (GaussianRationalPolynomialBuffers.pad_evaluation B t z)))
  ipra_enter [hi] using [A,P,M,B,RationalPolynomialGaussianEmbedding.subst_coefficients,subst_leftPad,subst_length,
    GaussianRationalPolynomialBuffers.subst_leftPad]
  exact (coefficient_lookup _ _ _ hi).eqTrans (pad_embedding _ _ _ hi)

theorem constant_value (a m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value (constantRow a m) m z ≐ embed a := by
  let C := singleton a
  have size : Γ ⊢[PRAAx] pred m + length C ≐ m :=
    (congrAdd (.eqRefl _) (singleton_length a)).eqTrans
      ((succ_eq_add_one _).eqSymm.eqTrans (RationalIntegerNormalization.positive_form hm).eqSymm)
  have e : Γ ⊢[PRAAx] value (constantRow a m) m z ≐ value C one z := by
    have u := append_zeros (Γ := Γ) C (pred m) z
    ipra_rw [size,singleton_length a] at u using [subst_value]
    exact u
  let A := RationalPolynomialGaussianEmbedding.coefficients C one
  refine e.eqTrans ((congrAp3 hornerF (coefficients_length C one) (.eqRefl A) (.eqRefl z)).eqTrans
    ((horner_succ A z zero).eqTrans ?_))
  exact (qadd_congr ((qmul_congr (horner_zero _ _) (.eqRefl _)).eqTrans (qmul_zero_left _))
    ((coefficient_lookup C one zero (le_refl one)).eqTrans (embed_congr (singleton_lookup a)))).eqTrans
      (qzero_add _ (embed_canonical _))

#print axioms append_zeros
#print axioms constant_value

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
