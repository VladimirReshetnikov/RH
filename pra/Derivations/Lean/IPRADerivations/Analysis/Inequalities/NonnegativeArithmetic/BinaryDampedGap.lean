import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFractionSumBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoSidedGap

/-! # Pointwise error for a truncated product of damped weights

In either range, factor the error allowance into the common scale 1/(Dq)
and the ordinary reciprocal 1/u. An omitted row may carry any
nonnegative majorant, including zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (fraction_congr)
open RationalOrderLaws (product_nonneg)
open RationalTwoSidedGap (gap enlarge ordered vanishing)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m V D q u h : PTm n}

private theorem scale (hd : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] rationalLE (fraction one (D*(q*u)))
      (multiply (fraction one (D*q)) (fraction one u)) :=
  rationalLE_congr (fraction_congr (.eqRefl _) (mul_assoc D q u)) (.eqRefl _)
    (RationalFiniteSum.fraction_reciprocal_bound one (Common.one_le_mul _ _ hd hq) hu)

theorem retained (hm : Γ ⊢[PRAAx] le two m) (hd : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] gap (damped m D (q*u)) (multiply (damped m D q) (damped m D u))
      (multiply (fraction one (D*q)) (fraction one u)) := by
  have h := product_close hm hd hq hu
  have den := Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hq hu)
  exact enlarge (ordered (fraction_order zero one _ _ (le_refl _) den (by ipra_le!))
    h.andE₁ h.andE₂) (scale hd hq hu)

theorem discarded (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] le one u)
    (cut : Γ ⊢[PRAAx] le (pw two (m*V)) (q*u)) :
    let D := pw two V
    Γ ⊢[PRAAx] gap scalarZero (multiply (damped m D q) (damped m D u))
      (multiply (fraction one (D*q)) (fraction one u)) := by
  intro D
  exact enlarge (vanishing (product_nonneg (damped_bounds m D hq).andE₁ (damped_bounds m D hu).andE₁)
    (product_tail hm hq hu cut)) (scale (pw_one_le Common.one_le_two V) hq hu)

theorem omitted (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] rationalLE scalarZero h) :
    Γ ⊢[PRAAx] gap scalarZero scalarZero (multiply (fraction one D) h) :=
  vanishing (RationalArgmin.reflexive _)
    (product_nonneg (fraction_order zero one _ _ (le_refl _) hd (by ipra_le!)) hh)

#print axioms retained
#print axioms discarded
#print axioms omitted

end LeanProofs.IPRA.Analysis.BinaryDamping
