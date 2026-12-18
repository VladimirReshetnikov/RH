import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuadraticDomain

/-! Two rational coefficients encode a Gaussian number in the basis
1, i. Negating the linear coefficient implements conjugation at i.
All identities hold on the evaluations, independently of normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalCartesianPolynomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr append append_length
  append_left append_right)
open GaussianArctangentCayleyValues (imaginaryPoint)
open GaussianInverseBinomialRows (negative_product negative_congr)
open GaussianRationalCartesian (coordinates conjugate)
open GaussianRationalConjugation (point point_congr point_add point_mul point_embed)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_negative)
open RationalMonicDomain (two_terms)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linear (b a : PTm n) := append (singleton b) (singleton a)

def code (q : PTm n) := linear (sndT q) (fstT q)

def opposite (P : PTm n) := linear (negative (entry P zero)) (entry P one)

ipra_subst linear
ipra_subst code [subst_linear]
ipra_subst opposite [subst_linear]

theorem size (b a : PTm n) : Γ ⊢[PRAAx] length (linear b a) ≐ two :=
  (append_length _ _).eqTrans ((congrAdd (singleton_length _) (singleton_length _)).eqTrans
    (succ_eq_add_one one).eqSymm)

theorem leading (b a : PTm n) : Γ ⊢[PRAAx] entry (linear b a) zero ≐ b :=
  (append_left (lt_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one))).eqTrans
    (singleton_lookup _)

theorem constant (b a : PTm n) : Γ ⊢[PRAAx] entry (linear b a) one ≐ a := by
  have hi : Γ ⊢[PRAAx] lt zero (length (singleton a)) :=
    lt_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one)
  have e : Γ ⊢[PRAAx] length (singleton b) + zero ≐ one := (add_zero _).eqTrans (singleton_length _)
  exact (entry_congr (.eqRefl _) e.eqSymm).eqTrans ((append_right hi).eqTrans (singleton_lookup _))

theorem value (P z : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients P two) z ≐
      qadd (qmul (embed (entry P zero)) z) (embed (entry P one)) :=
  two_terms _ _ _ _ (coefficients_length P two) (coefficient_lookup _ _ _ Common.one_le_two)
    (coefficient_lookup _ _ _ (le_refl two)) (embed_canonical _)

theorem linear_value (b a z : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients (linear b a) two) z ≐ qadd (qmul (embed b) z) (embed a) :=
  (value _ z).eqTrans (qadd_congr (qmul_congr (embed_congr (leading _ _)) (.eqRefl _))
    (embed_congr (constant _ _)))

theorem code_value (q : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients (code q) two) imaginaryPoint ≐ recode q :=
  (linear_value _ _ _).eqTrans (coordinates q)

theorem opposite_value (P z : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients (opposite P) two) z ≐
      evaluate (coefficients P two) (qnegative z) := by
  have shift (b : PTm n) : Γ ⊢[PRAAx] qmul (qnegative b) z ≐ qmul b (qnegative z) :=
    (negative_product _ _).eqSymm.eqTrans ((negative_congr (qmul_commutative _ _)).eqTrans
      ((negative_product _ _).eqTrans (qmul_commutative _ _)))
  exact (linear_value _ _ _).eqTrans ((qadd_congr
    ((qmul_congr (embed_negative _) (.eqRefl _)).eqTrans (shift _)) (.eqRefl _)).eqTrans
    (value _ _).eqSymm)

theorem conjugate_value (P z : PTm n) :
    Γ ⊢[PRAAx] point (evaluate (coefficients P two) z) ≐ evaluate (coefficients P two) (point z) :=
  (point_congr (value _ _)).eqTrans ((point_add _ _).eqTrans ((qadd_congr
    ((point_mul _ _).eqTrans (qmul_congr (point_embed _) (.eqRefl _))) (point_embed _)).eqTrans
    (value _ _).eqSymm))

theorem exact_conjugate (P : PTm n) :
    Γ ⊢[PRAAx] point (evaluate (coefficients P two) imaginaryPoint) ≐
      evaluate (coefficients (opposite P) two) imaginaryPoint :=
  (conjugate_value _ _).eqTrans ((GaussianRationalMonicReduction.evaluate_congr
    (.eqRefl _) conjugate).eqTrans (opposite_value _ _).eqSymm)

#print axioms code_value
#print axioms exact_conjugate

end LeanProofs.IPRA.Analysis.RationalCartesianPolynomial
