import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDegree
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! A product of nonzero canonical Gaussian rationals is nonzero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (canonical qzero subst_qzero)
open GaussianRationalPolynomialProductDegree (multiply_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_nonzero (f : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      let q := inst2 f (var 0) (Syn.shift x)
      canonical q ⋏ neg (q ≐ qzero))) :
    Γ ⊢[PRAAx] neg (qprod f N x ≐ qzero) := by
  ipra_induct_upto N (by simp [neg,Fm.QF]) using [neg,Fm.subst_bot,subst_qprod,subst_qzero]
  · exact .impI (gaussian_one_nonzero.impE ((product_zero f x).eqSymm.eqTrans Prf.hyp0))
  · ipra_step [ih,hi] using [neg,Fm.subst_bot,subst_qprod,subst_qzero]
    have a := h.allOpen.wk.wk.impE hi
    have nz := multiply_nonzero _ _ (product_canonical f _ _) a.andE₁ ih a.andE₂
    exact .impI (nz.wk.impE ((product_succ f _ _).eqSymm.eqTrans Prf.hyp0))

#print axioms product_nonzero

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct
