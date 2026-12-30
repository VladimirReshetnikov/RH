import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNaturalSum
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Nonnegative real parts after averaging binary signs

When every factor is zero or two, a single zero annihilates the coefficient.
Otherwise the full product scales its real part by a power of two. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianRationalHorner (qzero qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_one natural_point_mul)
open GaussianRationalNaturalSum (point_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalProductAlgebra (product_zero_at)
open GaussianPositiveRealArithmetic (sign sign_congr sign_multiply positive positive_congr
  positive_natural positive_zero)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open RationalGaussianEmbedding (axis_roundtrip)
open RationalGaussianRealPart (real_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The imaginary part of the coefficient is unrestricted. -/
theorem real_sign_product (c r : PTm n) (hc : Γ ⊢[PRAAx] sign (fstT c))
    (hr : Γ ⊢[PRAAx] positive r) :
    Γ ⊢[PRAAx] sign (fstT (qmul c r)) := by
  have e := (qmul_recode_right (Γ := Γ) c r).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (axis_roundtrip r hr.andE₁))
  exact sign_congr ((congrFst e).eqTrans (real_product c (fstT r))).eqSymm
    (sign_multiply _ _ hc hr.andE₂)

theorem binary_product (t : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 t (var 0) (Syn.shift x) ≐ qzero) ⋎
      (inst2 t (var 0) (Syn.shift x) ≐ naturalPoint two))) :
    Γ ⊢[PRAAx] (qprod t N x ≐ qzero) ⋎ (qprod t N x ≐ naturalPoint (pw two N)) := by
  ipra_induct_upto N using [subst_qprod,subst_qzero,subst_naturalPoint]
  · exact .orI₂ ((product_zero t x).eqTrans
      (natural_point_one.eqSymm.eqTrans (point_congr (pw_zero two).eqSymm)))
  · ipra_step [ih,_hi] using [subst_qprod,subst_qzero,subst_naturalPoint]
    ipra_scope i sh Δ
    have entry : Δ ⊢[PRAAx] (inst2 t i (sh x) ≐ qzero) ⋎
        (inst2 t i (sh x) ≐ naturalPoint two) := h.atBoundedStep
    ipra_cases ih as [off,on] with [entry]
    · exact .orI₁ ((product_succ t i (sh x)).eqTrans
        ((qmul_congr off (.eqRefl _)).eqTrans (qmul_zero_left _)))
    ipra_cases entry as [empty,full] with [on]
    · exact .orI₁ ((product_succ t i (sh x)).eqTrans
        ((qmul_congr (.eqRefl _) empty).eqTrans (qmul_zero_right _)))
    exact .orI₂ ((product_succ t i (sh x)).eqTrans ((qmul_congr on full).eqTrans
      ((natural_point_mul _ _).eqTrans (point_congr (pw_succ two i).eqSymm))))

theorem row_sign (t : PTm 2) (j N x c : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 t (var 0) (Syn.shift x) ≐ qzero) ⋎
      (inst2 t (var 0) (Syn.shift x) ≐ naturalPoint two)))
    (hc : Γ ⊢[PRAAx] (lt j N ⋏ inst2 t j x ≐ qzero) ⋎ sign (fstT c)) :
    Γ ⊢[PRAAx] sign (fstT (qmul c (qprod t N x))) := by
  ipra_cases hc as [off,nonneg] with [h]
  · exact (positive_congr ((qmul_congr (.eqRefl c) (product_zero_at t N j x off.andE₁ off.andE₂)).eqTrans
      (qmul_zero_right c)).eqSymm positive_zero).andE₂
  refine real_sign_product c _ nonneg ?_
  ipra_cases binary_product t N x h as [empty,full]
  · exact positive_congr empty.eqSymm positive_zero
  exact positive_congr full.eqSymm (positive_natural _)

#print axioms real_sign_product
#print axioms binary_product
#print axioms row_sign

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
