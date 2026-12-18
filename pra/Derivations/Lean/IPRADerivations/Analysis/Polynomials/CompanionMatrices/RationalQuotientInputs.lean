import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalQuotientBudget
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest

/-! # Normalized scalar inputs for a quotient

The unit weight already tests the recoded entries. A price for the
reciprocal of a pair of factors can be compared with a numerator
weight and a denominator cost directly in signed valuations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalDivision (divide reciprocal multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (normalized_at subst_normalized)
open RationalPrimeValuation (value nonzero)
open RationalPrimeValuationOrder (value_reciprocal value_divide integral_divide_of_le zle_congr)
open RationalWeightedLocal (coefficients subst_coefficients normalized_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b d w A B m : PTm n}

theorem RationalIntegralCompanion.normalized_rows
    (src : Γ ⊢[PRAAx] coefficients p scalarOne B m) :
    Γ ⊢[PRAAx] RationalIntegralCompanion.rows p (RationalScalarRows.rows (RationalPolynomialBuffersGaussianEmbedding.normalized B m) m) m := by
  apply RationalMonicBasisTest.field
  unfold RationalIntegralBuffers.coefficients
  ipra_enter [hi] with [src] using [subst_coefficients,subst_scalarOne,subst_entry,subst_normalized]
  exact RationalIntegralBuffers.transfer _
    ((normalized_at _ _ _ hi).eqTrans (multiply_one_left _).eqSymm) (RationalWeightedLocal.get _ _ _ _ _ src hi)

theorem RationalWeightedCompanion.reciprocal_pair (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (hd : Γ ⊢[PRAAx] nonzero d) (hw : Γ ⊢[PRAAx] nonzero w)
    (src : Γ ⊢[PRAAx] coefficients p w A m)
    (bound : Γ ⊢[PRAAx] zle (value p w + value p d) (-(value p a + value p b))) :
    Γ ⊢[PRAAx] RationalWeightedCompanion.rows p (divide (divide (reciprocal a) b) d)
      (RationalScalarRows.rows (RationalPolynomialBuffersGaussianEmbedding.normalized A m) m) m := by
  have l := value_reciprocal p a hp ha
  have r := value_divide p (reciprocal a) b hp l.andE₁ hb
  have t := value_divide p _ d hp r.andE₁ hd
  have e : Γ ⊢[PRAAx] ZT.eq (value p (divide (reciprocal a) b)) (-(value p a + value p b)) := by
    apply ZT.derive
    rw [ZT.toZ_eq r.andE₂,ZT.toZ_sub,ZT.toZ_eq l.andE₂,ZT.toZ_neg,ZT.toZ_neg,ZT.toZ_add]
    ring
  have paid : Γ ⊢[PRAAx] zle (value p w) (value p (divide (reciprocal a) b) - value p d) := by
    have h := zle_congr (.eqRefl _) e.eqSymm bound
    ipra_zle zsl h
  exact RationalWeightedCompanion.weaken hp
    (.andI hw (integral_divide_of_le hp hw (.impI (zle_congr (.eqRefl _) t.andE₂.eqSymm paid).wk)))
    (RationalWeightedCompanion.field _ _ _ _ (normalized_coefficients src))

#print axioms RationalIntegralCompanion.normalized_rows
#print axioms RationalWeightedCompanion.reciprocal_pair

end LeanProofs.IPRA.Analysis
