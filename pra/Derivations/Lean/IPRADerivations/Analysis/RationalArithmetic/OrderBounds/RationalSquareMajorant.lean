import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-! # Rational square bounds with explicit denominators

A square bounded by the Nth power of a ratio c/d ≥ 1 yields an
absolute value bound with denominator d^N. No square root is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSquareMajorant

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalL1 (scalarAbs scalar_square_represents)
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply add)
open RationalGaussianEmbedding (scalarOne scalarZero bounded_abs_iff bounded_embed_iff)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalOrderLaws (rationalLE_add_nonneg rationalLE_mul_nonneg)
open RationalScalarPowerGaussianEmbedding (power rational_power_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x z c d N q : PTm n}

theorem absolute_of_square (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply x x) (power (fraction c d) N)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs x) (fraction (pw c N) (pw d N)) := by
  have p := rational_power_representation _ _ _ N (fraction_represents c d hd)
  have h := comparison_to_cleared _ _ _ _ _ _ (scalar_square_represents x) p bound
  apply (bounded_abs_iff _ _ (pw_one_le hd N)).iffMp
  apply (bounded_embed_iff _ _ (pw_one_le hd N)).iffMpr
  exact Common.le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring)
    (Common.mul_le_mul h (pw_le_pw N hc)))

theorem fraction_add (a b u v : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] add (fraction a b) (fraction u v) ≐ fraction (a*v+u*b) (b*v) := by
  have h := Common.one_le_mul _ _ hb hv
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ h)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (fraction_represents _ _ hb) (fraction_represents _ _ hv))
    (fraction_represents _ _ h) h h
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_add]
  ipra_simps

theorem inverse_square_cap (hq : Γ ⊢[PRAAx] le one q) (hz : Γ ⊢[PRAAx] rationalLE scalarZero z)
    (h : Γ ⊢[PRAAx] rationalLE z (fraction one q)) :
    Γ ⊢[PRAAx] rationalLE (add scalarOne (multiply z z)) (fraction (succ (q*q)) (q*q)) := by
  have mul := rationalLE_congr (.eqRefl _) (fraction_multiply _ _ _ _ hq hq)
    (rationalLE_mul_nonneg hz hz h h)
  have addOne := fraction_add one one (one*one) (q*q) (le_refl one) (Common.one_le_mul _ _ hq hq)
  exact rationalLE_congr (.eqRefl _) (addOne.eqTrans (fraction_congr (by ipra_ring) (one_mul _)))
    (rationalLE_add_nonneg (reflexive _) mul)

#print axioms absolute_of_square
#print axioms fraction_add
#print axioms inverse_square_cap

end LeanProofs.IPRA.Analysis.RationalSquareMajorant
