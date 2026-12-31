import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianMonomialMassBound
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder

/-! # Finite exponential bounds for rational powers divided by factorials

If the nonnegative rational mass S is at most X/Q, observe the
exponential at (X/Q)·(Z/C). Extracting its D-th term pays for
F S^D / D! at the scale F (C/Z)^D. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalPowerExponentialBound

open_ipra
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianMonomialExponentialBound (cleared_power)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarSum)
open Products (fact)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalArithmetic (multiply)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalOrderLaws (rationalLE_mul_nonneg)
open RationalPowerOrder (rational_power_monotone rational_power_nonneg)
open RationalScalarPowerGaussianEmbedding (power power_canonical rational_power_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S X Q C Z D K A B : PTm n}

theorem power_fraction (X D : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] power (fraction X Q) D ≐ fraction (pw X D) (pw Q D) := by
  have pos := pw_one_le hq D
  exact canonical_equal _ _ _ _ _ _ (power_canonical _ _) (normalize_well_formed _ _ pos)
    (rational_power_representation _ _ _ D (fraction_represents _ _ hq))
    (fraction_represents _ _ pos) pos pos (ZT.eq_refl _)

theorem scaled (F : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] le one C)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] rationalLE scalarZero S) (mass : Γ ⊢[PRAAx] rationalLE S (fraction X Q))
    (degree : Γ ⊢[PRAAx] le D K)
    (bound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint (X*Z) (Q*C)) K) A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (fraction F (fact D)) (power S D))
      (multiply (fraction (F*pw C D) (pw Z D)) (fraction A B)) := by
  have hf : Γ ⊢[PRAAx] le one (fact D) := OrderTactics.factF_one_le _ _
  have weight := fraction_order (Γ := Γ) zero one F (fact D) (le_refl _) hf (by ipra_le!)
  refine transitive (rationalLE_mul_nonneg weight (rational_power_nonneg hs D) (reflexive _)
    (rational_power_monotone hs mass D)) ?_
  have q := pw_one_le hq D
  have z := pw_one_le hz D
  refine rationalLE_congr ((multiply_congr (.eqRefl _) (power_fraction X D hq)).eqTrans
    (fraction_multiply _ _ _ _ hf q)).eqSymm (fraction_multiply _ _ _ _ z hb).eqSymm ?_
  apply fraction_order _ _ _ _ (Common.one_le_mul _ _ hf q) (Common.one_le_mul _ _ z hb)
  have price := cleared_power _ _ _ _ _ _ (Common.one_le_mul _ _ hq hc) hb degree bound
  have split := le_congr (congrMul (.eqRefl _) (pw_mul_bases X Z D))
    (congrMul (.eqRefl _) (pw_mul_bases Q C D)) price
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left F split)

#print axioms power_fraction
#print axioms scaled

end LeanProofs.IPRA.Analysis.RationalPowerExponentialBound
