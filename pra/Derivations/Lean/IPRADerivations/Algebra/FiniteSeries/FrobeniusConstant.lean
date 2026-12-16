import IPRADerivations.Algebra.FiniteSeries.TranslatedSpeed
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation

/-! # A high Frobenius power is a scalar when the generator is nilpotent

In a monic packet of prime modulus `p` whose generator `Y` satisfies
`Y^(p^m) = 0`, every reduced vector `x` has `x^(p^m) = x₀·1`, with `x₀` its
constant coordinate (`frobenius_power_scalar`): `x` is the evaluation at `Y`
of its own coordinates (`monic_eval_self`), the Frobenius power moves inside
the evaluation (`frobenius_eval`), and the evaluation at zero keeps the
constant term (`tower_eval_origin`).

If moreover `x² = 1` and `p^m` is odd, then `x^(p^m) = x`, so `x` is the
scalar `x₀·1` (`square_root_scalar`). This applies to the coefficient at `p²`
of multiplication by an inert prime (`prime_leading_square`) in the reduction
of a weighted packet, whose generator is nilpotent: that coefficient is a
scalar, the constant coordinate of the entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open MonicCoefficients (monic_unit_action monic_eval_self)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- The evaluation of a tower at the zero vector is its constant row. -/
theorem tower_eval_origin (q F R S K J : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S (coeffZero q F) (succ K) J ≐
      coeffMul q F R S (coeffUnit q F R S) (entry J zero) := by
  have pos := le_trans Common.one_le_two hq
  have e1 : Γ ⊢[PRAAx] succ K ≐ one + K := by ipra_ring
  have z1 : Γ ⊢[PRAAx] coeffPower q F R S (coeffZero q F) one ≐ coeffZero q F :=
    (coeff_power_succ q F R S (coeffZero q F) zero).eqTrans (empty_product q F R S _)
  have one_eval : Γ ⊢[PRAAx] towerEval q F R S (coeffZero q F) one J ≐
      coeffMul q F R S (coeffUnit q F R S) (entry J zero) :=
    (tower_eval_succ q F R S (coeffZero q F) zero J).eqTrans
      ((sum_congr q F (tower_eval_zero q F R S _ J)
        (mul_pair_congr q F R S (coeff_power_zero q F R S _) (.eqRefl _))).eqTrans
        (zero_add_product q F R S _ _ pos))
  refine (tower_eval_congr q F R S (.eqRefl _) e1 (.eqRefl J)).eqTrans ?_
  refine (tower_eval_split q F R S (coeffZero q F) one K J hq hF hR).eqTrans ?_
  refine (sum_congr q F one_eval
    ((mul_pair_congr q F R S z1 (.eqRefl _)).eqTrans (empty_left_product q F R S _))).eqTrans ?_
  exact (add_comm_vec q F _ _).eqTrans (zero_add_product q F R S _ _ pos)

/-- With a nilpotent generator, the power `p^m` of a reduced vector is its constant coordinate. -/
theorem frobenius_power_scalar (p F R S x m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hx : Γ ⊢[PRAAx] coeffScale p F one x ≐ x)
    (nilY : Γ ⊢[PRAAx] coeffPower p F R S (basis p F one) (pw p m) ≐ coeffZero p F) :
    Γ ⊢[PRAAx] coeffPower p F R S x (pw p m) ≐ coeffScalar p F R S (entry x zero) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF1 := le_trans Common.one_le_two hF
  let Y := basis p F one
  let J := scalarImage p F F x
  have self : Γ ⊢[PRAAx] x ≐ towerEval p F R S Y F J :=
    ((tower_eval_packed p F R S Y F F x h2 hF1 hR (le_refl F)).eqTrans
      ((monic_eval_self p F R S x h2 hF hR).eqTrans hx)).eqSymm
  have frob := frobenius_eval p F R S Y F x m F hp hF1 hR (le_refl F)
  unfold frobeniusEvalFm at frob
  refine (power_base_congr' p F R S (pw p m) self).eqTrans (frob.eqTrans ?_)
  have hFs : Γ ⊢[PRAAx] F ≐ succ (pred F) := Common.pos_of_one_le hF1
  refine (tower_eval_congr p F R S nilY hFs (.eqRefl J)).eqTrans ?_
  refine (tower_eval_origin p F R S (pred F) J h2 hF1 hR).eqTrans ?_
  have ub := MonicCoefficients.unit_basis p F R S h2 hF1 hR
  refine (mul_pair_congr p F R S (.eqRefl _) (scalar_image_at p F F x zero hF1)).eqTrans ?_
  refine (coeff_scalar_right p F R S (entry x zero) _ _ pos hF1).eqTrans ?_
  exact scalar_right_congr p F _
    ((mul_pair_congr p F R S (.eqRefl _) ub.eqSymm).eqTrans (unit_square p F R S h2 hF1 hR))

/-- With a nilpotent generator and `p^m` odd, a square root of one is its constant coordinate. -/
theorem square_root_scalar (p F R S x m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hx : Γ ⊢[PRAAx] coeffScale p F one x ≐ x)
    (nilY : Γ ⊢[PRAAx] coeffPower p F R S (basis p F one) (pw p m) ≐ coeffZero p F)
    (hodd : Γ ⊢[PRAAx] pw p m ≐ succ (j + j))
    (hsq : Γ ⊢[PRAAx] coeffMul p F R S x x ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] x ≐ coeffScalar p F R S (entry x zero) := by
  have h2 := hp.andE₁
  have hF1 := le_trans Common.one_le_two hF
  have pj : Γ ⊢[PRAAx] coeffPower p F R S x (j + j) ≐ coeffUnit p F R S :=
    (coeff_power_add p F R S x j j h2 hF1 hR).eqTrans
      ((power_of_product p F R S x x j h2 hF1 hR).eqSymm.eqTrans
        ((power_base_congr' p F R S j hsq).eqTrans (coeff_power_unit_base p F R S j h2 hF1 hR)))
  have px : Γ ⊢[PRAAx] coeffPower p F R S x (pw p m) ≐ x :=
    (power_exponent_congr p F R S x hodd).eqTrans
      ((coeff_power_succ p F R S x (j + j)).eqTrans
        ((mul_pair_congr p F R S pj (.eqRefl x)).eqTrans
          ((monic_unit_action p F R S x h2 hF1 hR).eqTrans hx)))
  exact px.eqSymm.eqTrans (frobenius_power_scalar p F R S x m hp hF hR hx nilY)

#print axioms tower_eval_origin
#print axioms frobenius_power_scalar
#print axioms square_root_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
