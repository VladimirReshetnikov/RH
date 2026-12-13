import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormEntries

/-! A computable rational quotient of an integer coefficient is integral when its absolute numerator is divisible. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply represents value_equality)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value
  normalize_denominator divisor gcd_multiple quotient_multiple)
open RationalNormalForm (positive_integer_cancel)
open RationalRepresentations (represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (x R : PTm n) := normalize (numeratorOf x) R
ipra_subst quotient

theorem quotient_integer (x R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] dvd R (zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] denominatorOf (quotient x R) ≐ one := by
  have g : Γ ⊢[PRAAx] divisor (numeratorOf x) R ≐ R :=
    (QuarticStep.congrGcd (eq_of_dvd' (Common.pos_of_one_le hR) h) (.eqRefl _)).eqTrans (gcd_multiple _ R hR)
  exact (normalize_denominator _ _ hR).eqTrans
    ((congrAp2 quoF (Common.mul_one_right R).eqSymm g).eqTrans (quotient_multiple one R hR))

theorem quotient_exact (x R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] rationalEq x (multiply (natCode R) (quotient x R)) := by
  have q : Γ ⊢[PRAAx] represents (quotient x R) (numeratorOf x) R :=
    normalize_preserves_value _ _ hR
  have v := scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul R)
    (represents_multiply _ _ _ _ _ _ (natCode_represents R) q)
  have result : Γ ⊢[PRAAx] represents (multiply (natCode R) (quotient x R)) (numeratorOf x) one := by
    apply positive_integer_cancel R _ _ hR
    ipra_lc [represents] ZT.toZ_eq v
  exact value_equality _ _ (scalar_congr (.eqRefl _) (ZT.derive rfl) hx.eqSymm result)

#print axioms quotient_integer
#print axioms quotient_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormQuotient
