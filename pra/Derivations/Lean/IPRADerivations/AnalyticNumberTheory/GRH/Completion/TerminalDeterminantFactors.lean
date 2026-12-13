import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateReading
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! A rational upper bound on the absolute value gives the logarithmic estimate
for every power. Two independent rational factors may use separate prices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianPositiveRationalLogarithm (source)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_multiply)
open RationalPrimeValuation (nonzero value value_multiply value_power)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_valuation (p q z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] nonzero q) (hz : Γ ⊢[PRAAx] nonzero z) :
    Γ ⊢[PRAAx] nonzero (multiply q z) ⋏
      ZT.eq (value p (multiply q z)) (value p q + value p z) :=
  value_multiply p q z hp hq hz

theorem factor_cap (q z U V X Y : PTm n)
    (hv : Γ ⊢[PRAAx] le one V) (hy : Γ ⊢[PRAAx] le one Y)
    (hq : Γ ⊢[PRAAx] bounded (embed q) U V) (hz : Γ ⊢[PRAAx] bounded (embed z) X Y) :
    Γ ⊢[PRAAx] bounded (embed (multiply q z)) (U*X) (V*Y) :=
  bound_congr (embed_multiply q z).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hv hy hq hz)

variable {Δ : List (Fm PTm 1)}

theorem log_of_cap (q S U V D : PTm 1) (a : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q)
    (cap : Δ ⊢[PRAAx] bounded (embed q) U V) (rate : Δ ⊢[PRAAx] under U V D a) :
    Δ ⊢[PRAAx] logBound q S D (ZT.ofNat S*a) := by
  let A := zabs (numeratorOf (power q S))
  let B := denominatorOf (power q S)
  have src : Δ ⊢[PRAAx] source A B := .andI
    (value_power two q S PhiLower.prime_two hq).andE₁ (RationalArgmin.denominator_positive _)
  have raised := TerminalRateProduct.power S hd rate
  have cmp := TerminalCorrectedHeight.arch q S U V rate.andE₁.andE₂ cap
  have step := logarithm_order A B _ _ src raised.andE₁
    (le_congr (mul_comm _ _) (mul_comm _ _) cmp)
  exact .andI src (order_trans _ _ _ _ _ _ step raised.andE₂)

theorem log_of_factors (q z S U V X Y D : PTm 1) (a b : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q) (hz : Δ ⊢[PRAAx] nonzero z)
    (cq : Δ ⊢[PRAAx] bounded (embed q) U V) (cz : Δ ⊢[PRAAx] bounded (embed z) X Y)
    (pq : Δ ⊢[PRAAx] under U V D a) (pz : Δ ⊢[PRAAx] under X Y D b) :
    Δ ⊢[PRAAx] logBound (multiply q z) S D (ZT.ofNat S*(a+b)) :=
  log_of_cap _ _ _ _ _ _ hd (factor_valuation two q z PhiLower.prime_two hq hz).andE₁
    (factor_cap q z U V X Y pq.andE₁.andE₂ pz.andE₁.andE₂ cq cz)
    (TerminalRateProduct.product hd pq pz)

#print axioms factor_valuation
#print axioms factor_cap
#print axioms log_of_cap
#print axioms log_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
