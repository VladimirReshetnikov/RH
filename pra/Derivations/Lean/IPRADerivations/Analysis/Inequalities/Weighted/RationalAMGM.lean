import IPRADerivations.Analysis.Inequalities.Weighted.WeightedAMGM
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Arithmetic–geometric mean inequality for finite lists of rational codes

For a nonnegative list of length `m`, the product times `m^m` is at most
the `m`-th power of the sum. This form needs neither roots nor division.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalAMGM

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive eq_le)
open RationalAlgebra (multiply_congr multiply_associative positive_product)
open RationalArithmetic (add multiply subst_multiply represents order_of_representations)
open RationalDivision (rationalEq_multiply_one_left)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (ratProd subst_ratProd ratProd_zero ratProd_succ)
open RationalFiniteSum (sum subst_sum term)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalNonnegativeFiniteSums (sum_nonnegative nonnegativeRows_prefix subst_nonnegativeRows row_nonnegative)
open RationalNormalForm (denominator_positive)
open RationalPowerOrder (power_congr_term positive_natCode_pow)
open RationalRepresentationOrder (nonneg_part_represents)
open RationalRepresentations (represents_add represents_multiply)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero rational_power_representation)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Extend an AM–GM bound by one nonnegative entry. The initial prefix
can be empty, since the natural-number inequality also holds at zero. -/
theorem rational_amgm_step (k X v : PTm n)
    (hX : Γ ⊢[PRAAx] rationalLE scalarZero X) (hv : Γ ⊢[PRAAx] rationalLE scalarZero v) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (multiply (power (natCode (succ k)) (succ k)) (power X k)) v)
      (multiply (power (natCode k) k) (power (add X v) (succ k))) := by
  let m := succ k
  -- Clear both inputs with the same denominator, so both degree-m expressions
  -- have denominator D^m and the natural-number inequality applies directly.
  let D := denominatorOf X * denominatorOf v
  let a := monus (numeratorOf X).pos (numeratorOf X).neg * denominatorOf v
  let b := monus (numeratorOf v).pos (numeratorOf v).neg * denominatorOf X
  have hDm : Γ ⊢[PRAAx] le one (pw D m) :=
    pw_one_le (positive_product (denominator_positive X) (denominator_positive v)) m
  have hx := nonneg_part_represents hX
  have hy := nonneg_part_represents hv
  have ha : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D := by
    ipra_lc [represents, a, D] Groth.ι (Q.mk Γ (denominatorOf v)) * ZT.toZ_eq hx
  have hb : Γ ⊢[PRAAx] represents v (ZT.ofNat b) D := by
    ipra_lc [represents, b, D] Groth.ι (Q.mk Γ (denominatorOf X)) * ZT.toZ_eq hy
  have hab : Γ ⊢[PRAAx] represents (add X v) (ZT.ofNat (a + b)) D := by
    ipra_lc [represents, a, b, D] ZT.toZ_eq (represents_add _ _ _ _ _ _ hx hy)
  have hm := rational_power_representation _ _ _ m (natCode_represents (Γ := Γ) m)
  have hk := rational_power_representation _ _ _ k (natCode_represents (Γ := Γ) k)
  have hL := represents_multiply _ _ _ _ _ _
    (represents_multiply _ _ _ _ _ _ hm (rational_power_representation _ _ _ k ha)) hb
  have hR := represents_multiply _ _ _ _ _ _ hk (rational_power_representation _ _ _ m hab)
  have dL : Γ ⊢[PRAAx] (pw one m * pw D k) * D ≐ pw D m :=
    (congrMul (mul_eq_of_left_one (pw_base_one m)) (.eqRefl D)).eqTrans (pw_succ D k).eqSymm
  have dR : Γ ⊢[PRAAx] pw one k * pw D m ≐ pw D m := mul_eq_of_left_one (pw_base_one k)
  refine order_of_representations _ _ _ _ _ _
    (GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.eq_refl _) dL hL)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.eq_refl _) dR hR) hDm hDm ?_
  have hNat : Γ ⊢[PRAAx] le (pw m m * (pw a k * b)) (pw k k * pw (a + b) m) :=
    WeightedAMGM.one_step_all k a b
  ipra_zle 𝔞 (pw D m) * sl hNat

theorem rational_amgm_one_step (n₀ X v : PTm n)
    (hX : Γ ⊢[PRAAx] rationalLE scalarZero X) (hv : Γ ⊢[PRAAx] rationalLE scalarZero v) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (multiply (power (natCode (succ (succ n₀))) (succ (succ n₀))) (power X (succ n₀))) v)
      (multiply (power (natCode (succ n₀)) (succ n₀)) (power (add X v) (succ (succ n₀)))) :=
  rational_amgm_step (succ n₀) X v hX hv

/-- The arithmetic–geometric mean bound for a list of nonnegative rationals. -/
theorem rational_amgm_list (f : PTm 2) (m x : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegativeRows f m x) :
    Γ ⊢[PRAAx] rationalLE (multiply (power (natCode m) m) (ratProd f m x)) (power (sum f m x) m) := by
  ipra_induct_upto m (le_QF _ _) using
    [subst_rationalLE, subst_multiply, subst_power, subst_natCode, subst_ratProd, subst_sum]
  · ipra_rw [power_zero, ratProd_zero, power_zero] using [subst_rationalLE, subst_multiply]
    exact eq_le (rationalEq_multiply_one_left scalarOne)
  · ipra_step [ih, hi] with [hNN] using
      [subst_rationalLE, subst_multiply, subst_power, subst_natCode, subst_ratProd, subst_sum,
       subst_nonnegativeRows]
    ipra_scope k _ _ shifting [x]
    have hS := sum_nonnegative f k x' (nonnegativeRows_prefix (le_of_lt hi) hNN)
    have hv := row_nonnegative hNN hi
    have step := rational_amgm_step k (sum f k x') (term f k x') hS hv
    refine rationalLE_congr (multiply_congr (.eqRefl _) (ratProd_succ f k x').eqSymm)
      (power_congr_term (RationalFiniteSum.sum_succ f k x').eqSymm (.eqRefl _)) ?_
    -- Multiply by the final row and then by (k+1)^(k+1). The common
    -- positive factor k^k cancels on both sides.
    have nextRow := RationalAlgebra.multiply_monotone_right _ _ _
      (RationalRepresentationOrder.nonneg_num_of_rationalLE_zero hv) ih
    have scaled := RationalArithmetic.multiply_monotone _ _ _
      (le_of_lt (positive_natCode_pow (succ k))) nextRow
    refine RationalOrderLaws.cancel_positive_rationalLE (positive_natCode_pow k)
      (transitive ?_ step)
    exact rationalLE_congr
      ((multiply_congr (.eqRefl _) (multiply_associative _ _ _)).eqTrans
        (RationalNaturalProducts.multiply_interchange _ _ _))
      (multiply_associative _ _ _).eqSymm scaled

#print axioms rational_amgm_one_step
#print axioms rational_amgm_list

end LeanProofs.IPRA.Analysis.RationalAMGM
