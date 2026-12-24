import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.InductTactics

/-! # Products of fractions raised to a common power

The rational factors and the natural numerators and denominators may use
different parameters. Only the denominator factors need to be positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalEq)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq)
open RationalNonnegativePowers (fraction_congr fraction_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prod_pow_succ (U : PTm 2) (i z r : PTm n) : Γ ⊢[PRAAx]
    pw (ap2 (prodF U) (succ i) z) r ≐ pw (ap2 (prodF U) i z) r * pw (inst2 U i z) r :=
  (congrAp2 powF (.eqRefl r) (prod_succ' U i z)).eqTrans (pw_mul_bases _ _ _)

/-- Each product step normalizes the result, so the product codes agree literally. -/
theorem product_fraction_code (F R T : PTm 2) (J y z r : PTm n)
    (ht : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶ le one (inst2 T (var 0) (Syn.shift z))))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalEq (inst2 F (var 0) (Syn.shift y))
        (fraction (pw (inst2 R (var 0) (Syn.shift z)) (Syn.shift r))
          (pw (inst2 T (var 0) (Syn.shift z)) (Syn.shift r))))) :
    Γ ⊢[PRAAx] product F J y ≐
      fraction (pw (ap2 (prodF R) J z) r) (pw (ap2 (prodF T) J z) r) := by
  suffices both : Γ ⊢[PRAAx] le one (ap2 (prodF T) J z) ⋏
      (product F J y ≐ fraction (pw (ap2 (prodF R) J z) r) (pw (ap2 (prodF T) J z) r)) from
    both.andE₂
  ipra_induct_upto J (⟨le_QF _ _,trivial⟩) using [subst_product,subst_fraction]
  · have init (U : PTm 2) : Γ ⊢[PRAAx] pw (ap2 (prodF U) zero z) r ≐ one :=
      (congrAp2 powF (.eqRefl r) (prod_zero U z)).eqTrans (pw_base_one r)
    exact .andI (le_congr (.eqRefl _) (prod_zero T z).eqSymm (le_refl one))
      ((product_zero F y).eqTrans (fraction_congr (init R) (init T)).eqSymm)
  · ipra_step [ih,hi] using [subst_product,subst_fraction]
    have ti := ht.allOpen.wk.wk.impE hi
    refine .andI (le_congr (.eqRefl _) (prod_succ' T _ _).eqSymm
      (Common.one_le_mul _ _ ih.andE₁ ti)) ?_
    exact ipra_chain [product_succ F _ _,
      multiply_rationalEq_congr (rationalEq_of_eq ih.andE₂) (h.allOpen.wk.wk.impE hi),
      fraction_multiply _ _ _ _ (pw_one_le ih.andE₁ _) (pw_one_le ti _),
      (fraction_congr (prod_pow_succ R _ _ _) (prod_pow_succ T _ _ _)).eqSymm]

theorem product_fraction (F R T : PTm 2) (J y z r : PTm n)
    (ht : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶ le one (inst2 T (var 0) (Syn.shift z))))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalEq (inst2 F (var 0) (Syn.shift y))
        (fraction (pw (inst2 R (var 0) (Syn.shift z)) (Syn.shift r))
          (pw (inst2 T (var 0) (Syn.shift z)) (Syn.shift r))))) :
    Γ ⊢[PRAAx] rationalEq (product F J y)
      (fraction (pw (ap2 (prodF R) J z) r) (pw (ap2 (prodF T) J z) r)) :=
  rationalEq_of_eq (product_fraction_code F R T J y z r ht h)

#print axioms product_fraction_code
#print axioms product_fraction

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
