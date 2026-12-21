import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.Chain
import IPRADerivations.Core.InductTactics

/-! # Equality of finite rational products

Each multiplication returns a normalized code. Since the empty products also
agree literally, equality of the values at each index gives equality of the
product codes. The same argument gives exact formulas for shifting, multiplying
and repeating a factor.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProductLaws

open_ipra
open LeanProofs.IPRA (inst1 subst_inst1 inst2 subst_inst2 shiftBody inst2_shiftBody)
open RationalFiniteProduct (ratProd ratProd_zero ratProd_succ subst_ratProd)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq)
open RationalNaturalProducts (multiply_shuffle)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratProd_congr_bounded_code (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ratProd f N x ≐ ratProd g N y := by
  ipra_induct_upto N using [subst_ratProd]
  · exact (ratProd_zero f x).eqTrans (ratProd_zero g y).eqSymm
  · ipra_step [ih, hi] using [subst_ratProd]
    exact ipra_chain [ratProd_succ f _ _,
      multiply_rationalEq_congr (rationalEq_of_eq ih) (h.allOpen.wk.wk.impE hi),
      (ratProd_succ g _ _).eqSymm]

theorem ratProd_congr_bounded (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] rationalEq (ratProd f N x) (ratProd g N y) :=
  rationalEq_of_eq (ratProd_congr_bounded_code f g N x y h)

theorem ratProd_shift_code (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ratProd f (succ N) x ≐
      multiply (inst2 f zero x) (ratProd (shiftBody f) N x) := by
  ipra_induct N using [subst_ratProd, subst_multiply, subst_inst2]
  · exact ipra_chain [ratProd_succ f zero x, multiply_congr (ratProd_zero f x) (.eqRefl _),
      multiply_commutative _ _, multiply_congr (.eqRefl _) (ratProd_zero (shiftBody f) x).eqSymm]
  · ipra_step [ih] using [subst_ratProd, subst_multiply, subst_inst2]
    refine ipra_chain [ratProd_succ f _ _, multiply_congr ih (.eqRefl _), multiply_associative _ _ _,
      multiply_congr (.eqRefl _) ?_]
    refine .eqTrans ?_ (ratProd_succ (shiftBody f) _ _).eqSymm
    rw [inst2_shiftBody]
    exact .eqRefl _

theorem ratProd_shift (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd f (succ N) x)
      (multiply (inst2 f zero x) (ratProd (shiftBody f) N x)) :=
  rationalEq_of_eq (ratProd_shift_code f N x)

def mulBody (f g : PTm 2) : PTm 2 := multiply f g

@[simp] theorem inst2_mulBody (f g : PTm 2) (k x : PTm n) :
    inst2 (mulBody f g) k x = multiply (inst2 f k x) (inst2 g k x) := by
  simp only [mulBody, inst2, subst_multiply]

theorem ratProd_mul_code (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ratProd (mulBody f g) N x ≐ multiply (ratProd f N x) (ratProd g N x) := by
  ipra_induct N using [subst_ratProd, subst_multiply]
  · exact ipra_chain [ratProd_zero (mulBody f g) x, RationalDividedPowers.one_squared.eqSymm,
      multiply_congr (ratProd_zero f x).eqSymm (ratProd_zero g x).eqSymm]
  · ipra_step [ih] using [subst_ratProd, subst_multiply]
    refine ipra_chain [ratProd_succ (mulBody f g) _ _, multiply_congr ih ?_, multiply_shuffle _ _ _ _,
      multiply_congr (ratProd_succ f _ _).eqSymm (ratProd_succ g _ _).eqSymm]
    rw [inst2_mulBody]
    exact .eqRefl _

theorem ratProd_mul (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd (mulBody f g) N x)
      (multiply (ratProd f N x) (ratProd g N x)) :=
  rationalEq_of_eq (ratProd_mul_code f g N x)

def constBody (c : PTm 1) : PTm 2 := Syn.subst ![var 1] c

@[simp] theorem inst2_constBody (c : PTm 1) (k x : PTm n) :
    inst2 (constBody c) k x = inst1 c x := by
  simp only [inst2, constBody, inst1, Syn.subst_subst]
  congr 1; funext i; fin_cases i; rfl

theorem ratProd_const_code (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] ratProd (constBody c) N x ≐ power (inst1 c x) N := by
  ipra_induct N using [subst_ratProd, subst_power, subst_inst1]
  · exact (ratProd_zero (constBody c) x).eqTrans (power_zero _).eqSymm
  · ipra_step [ih] using [subst_ratProd, subst_power, subst_inst1]
    refine ipra_chain [ratProd_succ (constBody c) _ _, multiply_congr ih ?_, (power_succ _ _).eqSymm]
    rw [inst2_constBody]
    exact .eqRefl _

theorem ratProd_const (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd (constBody c) N x) (power (inst1 c x) N) :=
  rationalEq_of_eq (ratProd_const_code c N x)

#print axioms ratProd_congr_bounded_code
#print axioms ratProd_shift_code
#print axioms ratProd_mul_code
#print axioms ratProd_const_code

end LeanProofs.IPRA.Analysis.RationalProductLaws
