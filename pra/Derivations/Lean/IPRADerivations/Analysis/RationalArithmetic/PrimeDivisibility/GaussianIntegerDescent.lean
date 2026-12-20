import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianPrimeScaling
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-! # Cancelling a multiplier coprime to a real denominator

If a positive natural multiple of a canonical Gaussian rational is a real integer,
the original number is real and its reduced denominator divides the multiplier.
Coprimality therefore suffices to recover integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one eq_one_of_coprime_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open ComplexLogarithmRemainder (oneCode)
open GaussianPrimeScaling (qIntegral_mul_inv_scaled qmul_naturalPoint_ofGaussian_oneCode)
open RationalPrimeDivisibility (qIntegral qIntegral_congr qDivisible)
open GaussianRationalHorner (ofGaussian canonical qmul qmul_canonical qmul_represents)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianNaturalFraction (radius_reciprocal natural_radius radius_embedding)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_congr)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalCommonDenominator (has_den_of_representation has_den_congr)
open RationalGaussianEmbedding (axis_congr axis_multiply embed_axis canonical_axis_roundtrip)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isIntCell_of_coprime_multiplier {m q : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hCan : Γ ⊢[PRAAx] canonical q)
    (hInt : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint m) q))
    (hc : Γ ⊢[PRAAx] gcd (denominatorOf (fstT q)) m ≐ one) :
    Γ ⊢[PRAAx] isIntCell q := by
  let r := qmul (naturalPoint m) q
  let w := radiusPoint one m
  have inv : Γ ⊢[PRAAx] qmul w (naturalPoint m) ≐ qone :=
    (qmul_congr (.eqRefl w) (natural_radius m)).eqTrans (radius_reciprocal m one hm (le_refl one))
  have restore : Γ ⊢[PRAAx] qmul w r ≐ q := qmul_roundtrip w (naturalPoint m) q inv hCan
  have rep := qmul_represents w r _ _ m one hm (le_refl one)
    (radius_represents one m hm) (isIntCell_represents_native hInt)
  have den := has_den_of_representation _ _ _ (qmul_canonical w r)
    (Common.one_le_mul _ _ hm (le_refl one)) rep
  have dvd := (has_den_congr restore (Common.mul_one_right m) den).andE₁
  have hw := axis_congr (radius_embedding one m hm) (embed_axis _)
  have hr := axis_congr hInt.andE₂.eqSymm (embed_axis _)
  exact .andI
    (eq_one_of_coprime_dvd (Common.pos_of_one_le (RationalNormalForm.denominator_positive _)) hc dvd)
    (canonical_axis_roundtrip q hCan (axis_congr restore (axis_multiply w r hw hr))).eqSymm

theorem isIntCell_of_mul_pow_isIntCell_and_qIntegral {p e q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hCan : Γ ⊢[PRAAx] canonical q)
    (hInt : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint (pw p e)) q))
    (hLoc : Γ ⊢[PRAAx] qIntegral p q) :
    Γ ⊢[PRAAx] isIntCell q := by
  have hd := Common.pos_of_one_le (RationalNormalForm.denominator_positive (Γ := Γ) (fstT q))
  have cop := gcd_comm_one hd (gcd_prime hp hLoc.andE₁.andE₁)
  exact isIntCell_of_coprime_multiplier (pw_one_le (le_trans (le_succ_self one) hp.andE₁) e)
    hCan hInt (coprime_pow hd cop e)

/-- Divide an ordinary integer by a prime power certified to divide it locally. -/
theorem isIntCell_div_prime_power {p m x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] isIntCell x) (d : Γ ⊢[PRAAx] qDivisible p m x) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode (pw p m)) x) := by
  have hm := pw_one_le (le_trans (le_succ_self one) hp.andE₁) m
  refine isIntCell_of_mul_pow_isIntCell_and_qIntegral (e := m) hp (qmul_canonical _ _) ?_ ?_
  · exact isIntCell_congr (qmul_roundtrip _ _ _ (qmul_naturalPoint_ofGaussian_oneCode hm)
      (canonical_of_isIntCell h)).eqSymm h
  · exact qIntegral_congr p (qmul_congr (radius_congr (.eqRefl one) (one_mul (pw p m))) (.eqRefl x))
      (qIntegral_mul_inv_scaled hp (le_refl one) (not_dvd_one hp.andE₁) d)

theorem isIntCell_div_prime {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] isIntCell x) (d : Γ ⊢[PRAAx] qDivisible p one x) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode p) x) :=
  isIntCell_congr (qmul_congr (radius_congr (.eqRefl one) (pw_one p)) (.eqRefl x))
    (isIntCell_div_prime_power hp h d)

#print axioms isIntCell_div_prime_power
#print axioms isIntCell_div_prime
#print axioms isIntCell_of_coprime_multiplier
#print axioms isIntCell_of_mul_pow_isIntCell_and_qIntegral

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
