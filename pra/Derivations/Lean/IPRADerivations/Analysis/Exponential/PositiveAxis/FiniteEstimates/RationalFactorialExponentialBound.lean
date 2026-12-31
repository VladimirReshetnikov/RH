import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.RationalPowerExponentialBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalFactorialProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalIntegerNormalization

/-! # Estimating a factorial weight on a ball

The same finite exponential sample bounds every nonnegative mass
in the ball. The scale C/Z is chosen independently of its radius. -/

set_option autoImplicit false
set_option maxHeartbeats 625000
set_option maxRecDepth 15100

namespace LeanProofs.IPRA.Analysis.RationalFactorialProduct

open_ipra
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open GaussianMonomialMassBound (positive_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarSum)
open Products (fact)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (normalize_integer)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalOrderLaws (cancel_positive_rationalLE)
open RationalPowerExponentialBound (scaled)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S X Q C Z D K A B U V : PTm n}

theorem weight_fraction (F S D : PTm n) :
    Γ ⊢[PRAAx] rationalLE (weight F S D) (multiply (fraction F (fact D)) (power S D)) := by
  have hf : Γ ⊢[PRAAx] le one (fact D) := OrderTactics.factF_one_le _ _
  have c : Γ ⊢[PRAAx] multiply (natCode (fact D)) (fraction F (fact D)) ≐ natCode F :=
    (nat_mul_fraction hf (.eqRefl _)).eqTrans
      ((normalize_integer _ (ZT.ofNat F) _ hf (by ipra_lc)).eqTrans
        (normalize_integer _ _ _ (le_refl one) (by ipra_lc)).eqSymm)
  apply cancel_positive_rationalLE (factorial_positive D)
  exact rationalLE_congr (weight_cancel F S D).eqSymm
    ((multiply_congr c.eqSymm (.eqRefl _)).eqTrans (multiply_associative _ _ _))
    (RationalArgmin.reflexive _)

theorem exponential_bound (F : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] le one C)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one V)
    (hs : Γ ⊢[PRAAx] rationalLE scalarZero S) (mass : Γ ⊢[PRAAx] rationalLE S (fraction X Q))
    (degree : Γ ⊢[PRAAx] le D K) (radius : Γ ⊢[PRAAx] le ((X*Z)*V) (U*(Q*C)))
    (bound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint U V) K) A B) :
    Γ ⊢[PRAAx] rationalLE (weight F S D)
      (multiply (fraction (F*pw C D) (pw Z D)) (fraction A B)) :=
  RationalArgmin.transitive (weight_fraction F S D)
    (scaled F hq hc hz hb hs mass degree
      (positive_bound _ _ _ _ _ _ _ (Common.one_le_mul _ _ hq hc) hv hb radius bound))

#print axioms weight_fraction
#print axioms exponential_bound

end LeanProofs.IPRA.Analysis.RationalFactorialProduct
