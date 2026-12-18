import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicGramPrime
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedReduction

/-! A per-column local certificate for the exact polynomial pair.
A shift u on the r short columns of both tables costs (r+r)u before
taking the norm. The shift can be negative at a prime with a gain. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalPrimeValuation (nonzero value ratio value_ratio value_power value_multiply)
open RationalScalarPowerGaussianEmbedding (power)
open RationalPolynomialGram (gram)
open RationalScalarRows (shaped ready)
open RationalMonicGram (element)
open RationalMonicGramPrime (rational)
open RationalWeightedCompanion (rows)
open RationalWeightedGram (columns gram_integral)
open RationalWeightedLocal (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pair (p q r F m P Q h k d : PTm n) :=
  RationalIntegralBuffers.coefficients p F m ⋏ columns p q r P h k d ⋏ columns p q r Q h k d

def test (p r F m P Q h k d S : PTm n) (u e : ZT n) :=
  pair p (ratio p u.pos u.neg) r F m P Q h k d ⋏ zle (ZT.ofNat (S*(r+r))*u) e

export LeanProofs.IPRA.Analysis.RationalWeightedCompanion (field)

theorem reduced (p q r F m P Q h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (a : Γ ⊢[PRAAx] pair p q r F m P Q h k d) :
    Γ ⊢[PRAAx] rows p (power q (r+r)) (element F m P Q h k d) m := by
  have entries := gram_integral _ _ _ _ _ _ _ _ hp a.andE₂.andE₁ a.andE₂.andE₂
  have det := RationalWeightedDeterminant.output _ _ _ _ _ _ hp hr entries
  exact RationalWeightedReduction.output _ _ _ _ _ _ hp hm (shaped _ _) (shaped _ _)
    (RationalMonicBasisTest.field _ _ _ a.andE₁) (field _ _ _ _ det)

theorem integral (p q r F m P Q h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (a : Γ ⊢[PRAAx] pair p q r F m P Q h k d) :
    Γ ⊢[PRAAx] weighted p (power (power q (r+r)) m) (rational F m P Q h k d) := by
  have shape := (ready F m (gram P Q d h k) k (d+d) hm).andE₂.andE₂
  exact RationalWeightedMultiplicationMatrix.integral_norm _ _ _ _ _ hp hm (shaped _ _) shape
    (RationalMonicBasisTest.field _ _ _ a.andE₁) (reduced _ _ _ _ _ _ _ _ _ _ hp hm hr a)

theorem price (p m t x : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] weighted p (power (power (ratio p u.pos u.neg) t) m) x) :
    Γ ⊢[PRAAx] zle (-(value p x)) (ZT.ofNat m*(ZT.ofNat t*u)) := by
  let q := ratio p u.pos u.neg
  let v := value p (multiply (power (power q t) m) x)
  have base := value_ratio p u.pos u.neg hp
  have cols := value_power p q t hp base.andE₁
  have norm := value_power p (power q t) m hp cols.andE₁
  have prod := value_multiply p _ x hp norm.andE₁ hn
  have zeroDen := denominator_valuation_zero _ _ hp h
  have pos : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
    exact le_congr ((zero_add _).eqTrans zeroDen).eqSymm (.eqRefl _) (zero_le _)
  have total : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat m*(ZT.ofNat t*u)+value p x) := by
    refine zle_congr rfl ?_ pos
    unfold v q
    rw [ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_eq norm.andE₂,ZT.toZ_mul,ZT.toZ_eq cols.andE₂,
      ZT.toZ_mul,ZT.toZ_eq base.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_mul]
  ipra_zle zsl total

theorem bound (p r F m P Q h k d S : PTm n) (u e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (a : Γ ⊢[PRAAx] test p r F m P Q h k d S u e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d))) (ZT.ofNat m*e) := by
  have cost := price p m (r+r) _ u hp hn (integral _ _ _ _ _ _ _ _ _ _ hp hm hr a.andE₁)
  ipra_zle 𝔞 S*zsl cost + 𝔞 m*zsl a.andE₂

#print axioms reduced
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice

namespace LeanProofs.IPRA.Analysis.RationalWeightedGramPrice

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice
  (pair test field reduced integral price bound)

end LeanProofs.IPRA.Analysis.RationalWeightedGramPrice
