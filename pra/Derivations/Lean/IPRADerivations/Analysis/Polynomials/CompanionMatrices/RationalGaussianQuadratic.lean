import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerQuotient
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalCartesianPolynomial
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianQuadraticResidual

/-! A concrete presentation of the Gaussian rationals by X² + 1
and the substitution X ↦ −X. The distance from the conjugate of
the substituted point to the original point is at most its residual. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaussianQuadratic

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianArctangentCayleyValues (imaginaryPoint)
open GaussianInverseBinomialRows (negative_product negative_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalCartesian (pair_zero square residual_conjugation)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteProduct (raw_one_left)
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalMatrixFiniteSums (negative_recode)
open GaussianRationalMetric (qnegative bounded distanceBounded qnegative_canonical)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup subst_zeros)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalArithmetic (negative)
open RationalCartesianPolynomial (linear leading constant value linear_value)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_zero embed_one
  embed_negative subst_embed)
open RationalMonicDomain (quadratic_value)
open RationalMonicEulerQuotient (original)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup subst_coefficients)
open RationalScalarRows (rows row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modulus : PTm n := linear scalarZero scalarOne
def reflection : PTm n := linear (negative scalarOne) scalarZero

ipra_subst modulus [RationalCartesianPolynomial.subst_linear]
ipra_subst reflection [RationalCartesianPolynomial.subst_linear]

theorem original_value (z : PTm n) :
    Γ ⊢[PRAAx] evaluate (original modulus two) z ≐ qadd (qmul z z) qone := by
  have e (j : PTm n) (h : Γ ⊢[PRAAx] lt j two) :
      Γ ⊢[PRAAx] cell (rows modulus two) j zero ≐ entry modulus j :=
    (entry_congr (row_at _ _ _ h) (.eqRefl _)).eqTrans (singleton_lookup _)
  exact quadratic_value z
    ((embed_congr ((e zero Common.one_le_two).eqTrans (leading _ _))).eqTrans embed_zero)
    ((embed_congr ((e one (le_refl _)).eqTrans (constant _ _))).eqTrans embed_one)

theorem root : Γ ⊢[PRAAx] evaluate (original (modulus : PTm n) two) imaginaryPoint ≐ qzero :=
  (original_value _).eqTrans square

theorem reflection_value (z : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients reflection two) z ≐ qnegative z := by
  have e := (embed_negative (Γ := Γ) scalarOne).eqTrans (negative_congr embed_one)
  have p := (qmul_congr e (.eqRefl z)).eqTrans ((negative_product _ _).eqSymm.eqTrans
    ((negative_congr (raw_one_left _)).eqTrans (negative_recode _)))
  exact (linear_value _ _ z).eqTrans ((qadd_congr p embed_zero).eqTrans
    (qadd_zero_right _ (qnegative_canonical _)))

theorem conjugation_bound {z A B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (evaluate (original modulus two) z) A B) :
    Γ ⊢[PRAAx] distanceBounded (point (evaluate (coefficients reflection two) z)) z A B :=
  distance_congr (point_congr (reflection_value z)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (residual_conjugation hB (bound_congr (original_value z) (.eqRefl _) (.eqRefl _) h))

theorem zero_coefficients {P : PTm n}
    (h : Γ ⊢[PRAAx] evaluate (coefficients P two) imaginaryPoint ≐ qzero) :
    Γ ⊢[PRAAx] coefficients P two ≐ zeros two := by
  have hz := pair_zero ((value P _).eqSymm.eqTrans h)
  apply sequences_equal_of_entries
  ipra_enter [hi] with [hz] using [subst_coefficients,subst_zeros,subst_embed]
  refine (coefficient_lookup _ _ _ hi).eqTrans (Prf.eqTrans ?_ (zeros_lookup _ _ hi).eqSymm)
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [a,b] with [hz]
  · exact (embed_congr (entry_congr (.eqRefl _)
      (le_antisymm (Common.le_of_lt_succ a) (zero_le _)))).eqTrans hz.andE₁
  exact (embed_congr (entry_congr (.eqRefl _) b)).eqTrans hz.andE₂

#print axioms root
#print axioms conjugation_bound
#print axioms zero_coefficients

end LeanProofs.IPRA.Analysis.RationalGaussianQuadratic
