import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers

/-! # The scalar inequality in the Hadamard induction

The determinant bound follows by distributing a rational power and
canceling the positive factor d^(2k). The pivot d is strictly positive,
including when the remaining dimension k is zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalEq rationalLE_congr eq_le transitive)
open RationalArithmetic (multiply represents)
open RationalDivision (positive)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalProducts (multiply_interchange)
open RationalOrderLaws
  (cancel_positive_rationalLE positive_of_le_pos positive_of_nonzero_nonneg rationalLE_mul_pos_left)
open RationalPowerOrder (positive_power power_congr_term rational_power_nonneg)
open RationalPrimeValuation (nonzero_iff_of_representation)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero rationalLE_zero_of_nonneg_num)
open RationalScalarPowerGaussianEmbedding (power power_succ)
open RationalSupMetric (numeratorOf)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive-factor cancellation for the original rational order.
The two compared operands may be signed and need no canonicality guard. -/
theorem cancel_positive_rational_factor (c a b N E : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] represents c (ZT.ofNat N) E)
    (h : Γ ⊢[PRAAx] rationalLE (multiply c a) (multiply c b)) : Γ ⊢[PRAAx] rationalLE a b := by
  have nz := (nonzero_iff_of_representation hE hc).iffMpr
    (le_congr (.eqRefl _) (zabs_ofNat N).eqSymm hN)
  have nn := RationalOppositeSignProduct.nonnegative_of_representation _ _ _ hE hc (zero_le N)
  exact cancel_positive_rationalLE (positive_of_nonzero_nonneg nz nn) h

export LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding
  (rational_power_representation subst_powerRepresentation)

/-- A nonnegative numerator stays nonnegative under the original
rational power program. -/
theorem power_sign (q k : PTm n)
    (hq : Γ ⊢[PRAAx] le (numeratorOf q).neg (numeratorOf q).pos) :
    Γ ⊢[PRAAx] le (numeratorOf (power q k)).neg (numeratorOf (power q k)).pos :=
  nonneg_num_of_rationalLE_zero (rational_power_nonneg (rationalLE_zero_of_nonneg_num (a := q) hq) k)

/-- The same power code preserves a nonnegative lower bound, also
for a zero base or a zero exponent. -/
theorem power_nonnegative (q k : PTm n) (hq : Γ ⊢[PRAAx] rationalLE scalarZero q) :
    Γ ⊢[PRAAx] rationalLE scalarZero (power q k) :=
  rational_power_nonneg hq k

/-- Multiplicativity for the original rational power output codes. -/
theorem rational_power_product (a b k : PTm n) : Γ ⊢[PRAAx]
    power (multiply a b) k ≐ multiply (power a k) (power b k) :=
  RationalDividedPowers.distributed a b k

/-- Adding exponents for the original rational power output codes. -/
theorem rational_power_add (a i j : PTm n) : Γ ⊢[PRAAx]
    power a (i+j) ≐ multiply (power a i) (power a j) :=
  RationalDividedPowers.joined a i j

theorem rational_power_square (a k : PTm n) : Γ ⊢[PRAAx] power (multiply a a) k ≐ power a (two*k) :=
  (rational_power_product a a k).eqTrans ((rational_power_add a k k).eqSymm.eqTrans
    (power_congr_term (.eqRefl a) (by ipra_ring)))

/-- The induction bound with the same rational powers as the
coefficient and determinant identities. Every numerical exponent
and every rational input remain open in the iPRA derivation. -/
theorem hadamard_scalar_step (d L D R k : PTm n)
    (hd : Γ ⊢[PRAAx] lt (numeratorOf d).neg (numeratorOf d).pos)
    (hcap : Γ ⊢[PRAAx] rationalLE d L)
    (heq : Γ ⊢[PRAAx] rationalEq (multiply (power d (two*k)) D) (multiply d R))
    (hR : Γ ⊢[PRAAx] rationalLE R (power (multiply (multiply d d) L) k)) :
    Γ ⊢[PRAAx] rationalLE D (power L (succ k)) := by
  let p := power L k
  have pos : Γ ⊢[PRAAx] positive d := hd
  have product : Γ ⊢[PRAAx] power (multiply (multiply d d) L) k ≐ multiply (power d (two*k)) p :=
    (rational_power_product _ _ k).eqTrans (multiply_congr (rational_power_square d k) (.eqRefl p))
  have scaled := transitive (eq_le heq) (rationalLE_congr (.eqRefl _)
    ((multiply_congr (.eqRefl d) product).eqTrans (multiply_interchange _ _ _))
    (rationalLE_mul_pos_left pos hR))
  have canceled := cancel_positive_rationalLE (positive_power d (two*k) pos) scaled
  have hp := positive_power L k (positive_of_le_pos pos hcap)
  exact transitive canceled (rationalLE_congr (multiply_commutative p d) (power_succ L k).eqSymm
    (rationalLE_mul_pos_left hp hcap))

theorem actual_hadamard_scalar_step_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (lt (numeratorOf (var 0)).neg (numeratorOf (var 0)).pos ⟶ rationalLE (var 0) (var 1) ⟶
      rationalEq (multiply (power (var 0) (two*var 4)) (var 2)) (multiply (var 0) (var 3)) ⟶
      rationalLE (var 3) (power (multiply (multiply (var 0) (var 0)) (var 1)) (var 4)) ⟶
      rationalLE (var 2) (power (var 1) (succ (var 4)))) := by
  refine closeUniv 5 ?_
  ipra_enter [hd, hcap, heq, hR]
  exact hadamard_scalar_step _ _ _ _ _ hd hcap heq hR

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar
