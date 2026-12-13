import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsPrices

/-! Read the absolute value of the rational determinant itself.
The cap and its signed logarithmic price can both use the decoded
numerator and denominator, even after normalization or cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianPositiveRationalLogarithm (source)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open RationalGaussianEmbedding (embed embed_represents native)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries diagonal_determinant_valuation)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem absolute_cap (q : PTm n) :
    Γ ⊢[PRAAx] bounded (embed q) (zabs (numeratorOf q)) (denominatorOf q) := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf q)) ≐
      zabs (numeratorOf q)*zabs (numeratorOf q) := by
    apply deriveNat
    rw [native,normSq_code,zabs_sq]
    simp [ZT.toZ_ofNat,pow_two]
  exact bounded_of_same_denominator (RationalArgmin.denominator_positive q) (embed_represents q)
    (le_congr e.eqSymm (.eqRefl _) (le_refl _))

theorem absolute_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b := by
  have src : Γ ⊢[PRAAx] source (zabs (numeratorOf q)) (denominatorOf q) :=
    .andI hq (RationalArgmin.denominator_positive q)
  have e := DeterminantTenRootCap.cleared_bound q U V rate.andE₁.andE₂ cap
  have cmp := logarithm_order _ _ _ _ src rate.andE₁ (le_congr (mul_comm _ _) (mul_comm _ _) e)
  exact .andI src (order_trans _ _ _ _ _ _ cmp rate.andE₂)

theorem rational_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) (capProduct U m) (capProduct V m) ⋏
      under (capProduct U m) (capProduct V m) D (b.sum m y) := by
  intro Q
  exact .andI (diagonal_determinant_valuation two q m PhiLower.prime_two hs).andE₁
    (.andI (determinant_cap _ _ _ _ caps) (under_of_factors _ _ _ _ _ _ hd rates))

theorem absolute_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    let X := zabs (numeratorOf Q)
    let Y := denominatorOf Q
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) X Y ⋏ under X Y D (b.sum m y) := by
  intro Q X Y
  have h := rational_of_factor_prices _ _ _ _ _ _ _ hd hs caps rates
  exact .andI h.andE₁ (.andI (absolute_cap Q)
    (absolute_under _ _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂))

#print axioms absolute_cap
#print axioms absolute_under
#print axioms rational_of_factor_prices
#print axioms absolute_of_factor_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
