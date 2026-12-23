import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers

/-! # Collecting a common power of rational correction factors

The three lists can have different parameters. Pointwise equality
of rational values gives equality of the two normalized product codes.
Nonvanishing is needed only to construct a correction by division. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProductCorrection

open_ipra
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDividedPowers (distributed one_squared scalar_one_power shuffle)
open RationalDivision (multiply_rationalEq_congr multiply_reciprocal_left rationalEq_multiply_one_right
  rationalEq_of_eq rationalEq_trans reciprocal)
open RationalFiniteProduct (product product_succ product_zero subst_product)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (power powerF subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_correction {c : PTm n} (x m : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply x (power (reciprocal c) m)) (power c m)) x := by
  have cancel := (distributed (Γ := Γ) (reciprocal c) c m).eqSymm.eqTrans
    ((congrAp2 powerF (.eqRefl m) (multiply_reciprocal_left c hc)).eqTrans (scalar_one_power m))
  exact rationalEq_trans (rationalEq_of_eq ((multiply_associative x _ _).eqTrans
    (multiply_congr (.eqRefl x) cancel))) (rationalEq_multiply_one_right x)

private theorem step (f g c : PTm 2) (i m x y z : PTm n)
    (ih : Γ ⊢[PRAAx] multiply (product f i x) (power (product c i z) m) ≐ product g i y)
    (entry : Γ ⊢[PRAAx] rationalEq (multiply (inst2 f i x) (power (inst2 c i z) m))
      (inst2 g i y)) :
    Γ ⊢[PRAAx] multiply (product f (succ i) x) (power (product c (succ i) z) m) ≐
      product g (succ i) y := by
  have split := (congrAp2 powerF (.eqRefl m) (product_succ (Γ := Γ) c i z)).eqTrans
    (distributed (product c i z) (inst2 c i z) m)
  exact (multiply_congr (product_succ f i x) split).eqTrans
    ((shuffle _ _ _ _).eqTrans ((multiply_rationalEq_congr (rationalEq_of_eq ih) entry).eqTrans
      (product_succ g i y).eqSymm))

variable (f g c : PTm 2) (N m x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (multiply (inst2 f (var 0) (Syn.shift x))
        (power (inst2 c (var 0) (Syn.shift z)) (Syn.shift m)))
        (inst2 g (var 0) (Syn.shift y))))

include h

theorem product_correction_code :
    Γ ⊢[PRAAx] multiply (product f N x) (power (product c N z) m) ≐ product g N y := by
  ipra_induct_upto N using [subst_multiply,subst_power,subst_product]
  · have u := (congrAp2 powerF (.eqRefl m) (product_zero (Γ := Γ) c z)).eqTrans (scalar_one_power m)
    exact (multiply_congr (product_zero f x) u).eqTrans
      (one_squared.eqTrans (product_zero g y).eqSymm)
  ipra_step [ih,hi] using [subst_multiply,subst_power,subst_product]
  exact step f g c _ _ _ _ _ ih (h.allOpen.wk.wk.impE hi)

theorem product_correction :
    Γ ⊢[PRAAx] rationalEq (multiply (product f N x) (power (product c N z) m)) (product g N y) :=
  rationalEq_of_eq (product_correction_code f g c N m x y z h)

#print axioms reciprocal_correction
#print axioms product_correction_code
#print axioms product_correction

end LeanProofs.IPRA.Analysis.RationalProductCorrection
