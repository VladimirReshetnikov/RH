import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOppositeSignProduct
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.AlgebraTactics

/-!
# Order and equality for signed representatives of rational numbers

Clearing the supplied denominators in a comparison only requires positivity
of the *decoded* denominators. This also gives a way to carry a supplied
representative across rational equality, including when its denominator is zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalRepresentationOrder

open_ipra
open LeanProofs.IPRA.AlgebraTactics (zt_mul_le_cancel_nat_left)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents natCode_nonnegative)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE rationalEq denominator_positive eq_le to_zle)
open RationalArithmetic (multiply represents)
open RationalDivision (divide positive positive_nonzero multiply_divide_cancel
  rationalEq_of_eq rationalEq_recode rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear the denominators of two supplied signed representatives. -/
theorem zle_of_rationalLE_repr {x y : PTm n} {ux uy : ZT n} {Dx Dy : PTm n}
    (hx : Γ ⊢[PRAAx] represents x ux Dx) (hy : Γ ⊢[PRAAx] represents y uy Dy)
    (hxy : Γ ⊢[PRAAx] rationalLE x y) :
    Γ ⊢[PRAAx] zle (ZT.ofNat Dy * ux) (ZT.ofNat Dx * uy) := by
  apply zt_mul_le_cancel_nat_left (positive_product (denominator_positive x) (denominator_positive y))
  have h := to_zle x y hxy
  have ex := ZT.toZ_eq hx
  have ey := ZT.toZ_eq hy
  refine zle_of_comb ((Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ Dy)) * zsl h) ?_
    (nn_mul (nn_mul (nn_term Dx) (nn_term Dy)) (nn_zsl h))
  rw [zsl_def]
  zsimp
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at ex ey ⊢
  linear_combination
    -(Groth.ι (Q.mk Γ Dy) * Groth.ι (Q.mk Γ (denominatorOf y))) * ex +
    (Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ (denominatorOf x))) * ey

theorem zt_eq_of_rationalEq_repr {x y : PTm n} {ux uy : ZT n} {Dx Dy : PTm n}
    (hx : Γ ⊢[PRAAx] represents x ux Dx) (hy : Γ ⊢[PRAAx] represents y uy Dy)
    (hxy : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat Dy * ux) (ZT.ofNat Dx * uy) :=
  le_antisymm (zle_of_rationalLE_repr hx hy (eq_le hxy))
    (zle_of_rationalLE_repr hy hx (eq_le (rationalEq_symm hxy)))

theorem represents_of_rationalEq {q r : PTm n} {u : ZT n} {D : PTm n}
    (hqr : Γ ⊢[PRAAx] rationalEq q r)
    (hr : Γ ⊢[PRAAx] represents r u D) :
    Γ ⊢[PRAAx] represents q u D := by
  ipra_lc [represents] -ZT.toZ_eq (zt_eq_of_rationalEq_repr (represents_self q) hr hqr)

/-- An integral code represents its decoded numerator with denominator one. -/
theorem represents_numerator_of_denominator_one {x : PTm n}
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] represents x (numeratorOf x) one :=
  GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive rfl) h (represents_self x)

/-- Multiplicativity of absolute values for three integer representatives.
The rational codes need not themselves have denominator one. -/
theorem zabs_mul_of_rationalEq {r x y : PTm n} {a b c : ZT n}
    (hx : Γ ⊢[PRAAx] represents x b one) (hy : Γ ⊢[PRAAx] represents y c one)
    (h : Γ ⊢[PRAAx] rationalEq r (multiply x y)) (hr : Γ ⊢[PRAAx] represents r a one) :
    Γ ⊢[PRAAx] zabs b * zabs c ≐ zabs a := by
  have prod := represents_multiply x y b c one one hx hy
  have eq := ZT.toZ_eq (zt_eq_of_rationalEq_repr hr prod h)
  refine (Foundations.GapDecision.zabs_mul b c).eqSymm.eqTrans (zabs_congr ?_)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, map_mul, map_one] at eq ⊢
  linear_combination -eq

theorem nonneg_num_of_rationalLE_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos :=
  GaussianRationalL1.nonnegative_of_lower scalarZero a (natCode_nonnegative zero) h

/-- Nonnegative rational codes can use a natural numerator without changing the denominator. -/
theorem nonneg_part_represents {a : PTm n} (h : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    let m := monus (numeratorOf a).pos (numeratorOf a).neg
    Γ ⊢[PRAAx] represents a (ZT.ofNat m) (denominatorOf a) := by
  intro m
  have hd : Γ ⊢[PRAAx] (numeratorOf a).pos ≐ (numeratorOf a).neg + m :=
    eq_add_of_le (nonneg_num_of_rationalLE_zero h)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_lc -Groth.ι (Q.mk Γ (denominatorOf a)) * natEq hd

theorem rationalLE_zero_of_nonneg_num {a : PTm n}
    (h : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos) :
    Γ ⊢[PRAAx] rationalLE scalarZero a :=
  RationalOppositeSignProduct.nonnegative_of_representation _ _ _
    (denominator_positive a) (represents_self a) h

theorem rationalEq_zero_of_num_eq {a : PTm n}
    (h : Γ ⊢[PRAAx] (numeratorOf a).neg ≐ (numeratorOf a).pos) :
    Γ ⊢[PRAAx] rationalEq a scalarZero :=
  RationalArgmin.antisymm
    (RationalOppositeSignProduct.nonpositive_of_representation _ _ _
      (denominator_positive a) (represents_self a) (le_congr h (.eqRefl _) (le_refl _)))
    (rationalLE_zero_of_nonneg_num (le_congr (.eqRefl _) h (le_refl _)))

theorem natCode_nonneg_rat (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (natCode k) :=
  GaussianRationalSyntheticBounds.natCode_order zero k (zero_le k)

theorem positive_natCode_of_pos {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] positive (natCode k) := by
  have hNat : Γ ⊢[PRAAx] (numeratorOf (natCode k)).pos ≐
      (numeratorOf (natCode k)).neg + k * denominatorOf (natCode k) := by
    have he := ZT.toZ_eq (natCode_represents (Γ := Γ) k)
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
    simp only [ZT.toZ] at he
    ipra_lc -he
  have hP := positive_product hk (denominator_positive (natCode k))
  ipra_le sl hP with natEq hNat

theorem scalar_one_positive : Γ ⊢[PRAAx] positive (scalarOne : PTm n) :=
  positive_natCode_of_pos (le_refl one)

theorem scalar_one_nonzero : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (scalarOne : PTm n) :=
  positive_nonzero scalar_one_positive

/-- Dividing natural codes gives the original fraction, even before reduction. -/
theorem nat_ratio_represents (p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] represents (divide (natCode p) (natCode q)) (ZT.ofNat p) q := by
  let r := divide (natCode p) (natCode q)
  have hmul : Γ ⊢[PRAAx] rationalEq (multiply r (natCode q)) (natCode p) :=
    rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel _ _
      (positive_nonzero (positive_natCode_of_pos hq)))) (rationalEq_recode _)
  have hr := represents_multiply (Γ := Γ) r (natCode q) _ _ _ _
    (represents_self r) (natCode_represents q)
  ipra_lc [represents, r] -ZT.toZ_eq (zt_eq_of_rationalEq_repr hr (natCode_represents p) hmul)

#print axioms zle_of_rationalLE_repr
#print axioms zt_eq_of_rationalEq_repr
#print axioms represents_of_rationalEq
#print axioms represents_numerator_of_denominator_one
#print axioms zabs_mul_of_rationalEq
#print axioms nonneg_part_represents
#print axioms rationalEq_zero_of_num_eq
#print axioms nat_ratio_represents

end LeanProofs.IPRA.Analysis.RationalRepresentationOrder
