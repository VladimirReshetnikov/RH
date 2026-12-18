import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftRatio
import IPRADerivations.Core.LinearCombination

/-! # A common multiplier for a family of Gram determinant ratios

The multiplier uses only the reference compression and the chosen
scalar M. At each prime the other compression may come from a different
embedding or operator. The scalar price is that of M / ρ per column. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPrimeValuation (nonzero value value_multiply value_power congr_value)
open RationalPrimeValuationOrder (value_divide nonzero_divide)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m H' V' U' m' k ρ p M : PTm n}

def multiplier (H V U m k M : PTm n) :=
  multiply (determinant (compressed H V U m k) k) (power M k)

def gramRatio (H V m H' V' m' k : PTm n) :=
  divide (determinant (metricGram H V m k) k) (determinant (metricGram H' V' m' k) k)

ipra_subst multiplier [subst_multiply,subst_determinant,subst_compressed,subst_power]
ipra_subst gramRatio [subst_divide,subst_determinant,subst_metricGram]

theorem multiplier_nonzero
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hm : Γ ⊢[PRAAx] nonzero M) :
    Γ ⊢[PRAAx] nonzero (multiplier H V U m k M) :=
  (value_multiply two _ _ prime_two (compressed_nonzero h a) (value_power two M k prime_two hm).andE₁).andE₁

private theorem value_corrected {b c d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] nonzero ρ) (hm : Γ ⊢[PRAAx] nonzero M)
    (hb : Γ ⊢[PRAAx] nonzero b) (hc : Γ ⊢[PRAAx] nonzero c) (hd : Γ ⊢[PRAAx] nonzero d)
    (e : Γ ⊢[PRAAx] rationalEq (multiply b c) (divide d (power ρ k))) :
    let x := multiply b (multiply c (power M k))
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (value p d + ZT.ofNat k * value p (divide M ρ)) := by
  have u := value_power p M k hp hm
  have v := value_power p ρ k hp hr
  have r := value_divide p M ρ hp hm hr
  have y := value_multiply p _ _ hp hc u.andE₁
  have z := value_multiply p _ _ hp hb y.andE₁
  have l := value_multiply p _ _ hp hb hc
  have t := value_divide p _ _ hp hd v.andE₁
  have g := congr_value p _ _ hp t.andE₁ e
  refine .andI z.andE₁ ?_
  ipra_lc ZT.toZ_eq z.andE₂ + ZT.toZ_eq y.andE₂ + ZT.toZ_eq u.andE₂ - ZT.toZ_eq l.andE₂ +
    ZT.toZ_eq g.andE₂ + ZT.toZ_eq t.andE₂ - ZT.toZ_eq v.andE₂ - 𝔞 k * ZT.toZ_eq r.andE₂

theorem value_gramRatio (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (h' : Γ ⊢[PRAAx] nonzero (determinant (metricGram H' V' m' k) k))
    (hr : Γ ⊢[PRAAx] nonzero ρ)
    (e : Γ ⊢[PRAAx] matEq (pairing H' V' U' m' k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hm : Γ ⊢[PRAAx] nonzero M) :
    let x := multiply (gramRatio H V m H' V' m' k) (multiplier H V U m k M)
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x)
      (value p (determinant (compressed H' V' U' m' k) k) + ZT.ofNat k * value p (divide M ρ)) :=
  value_corrected hp hr hm (nonzero_divide h h') (compressed_nonzero h a) (second_nonzero h' hr e a)
    (determinant_times_compression h h' hr e)

#print axioms multiplier_nonzero
#print axioms value_gramRatio

end LeanProofs.IPRA.Analysis.RationalLiftCompression
