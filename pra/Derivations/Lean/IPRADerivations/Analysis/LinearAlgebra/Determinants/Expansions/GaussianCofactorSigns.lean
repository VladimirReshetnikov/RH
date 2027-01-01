import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.Chain

/-! # Products of cofactor signs

The product of signs of a family of numerical exponents is the
sign of their sum. In particular the result is an integral unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLaplace

open_ipra
open GaussianIntegerCell (isIntCell isIntCell_congr isIntCell_qone isIntCell_qnegative)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_sign_cases (i : PTm n) :
    Γ ⊢[PRAAx] (unitSign i ≐ qone) ⋎ (unitSign i ≐ qnegative qone) :=
  .orE (par_cases i) (.orI₁ (sign_bit_even _ Prf.hyp0)) (.orI₂ (sign_bit_odd _ Prf.hyp0))

theorem unit_sign_integer (i : PTm n) : Γ ⊢[PRAAx] isIntCell (unitSign i) :=
  .orE (unit_sign_cases i) (isIntCell_congr Prf.hyp0.eqSymm isIntCell_qone)
    (isIntCell_congr Prf.hyp0.eqSymm (isIntCell_qnegative isIntCell_qone))

theorem unit_sign_congr {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] unitSign i ≐ unitSign j := by
  ipra_rw [h] using [subst_unitSign]

theorem product_of_signs (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ unitSign (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qprod A N x ≐ unitSign (ap2 (sumF B) N y) := by
  ipra_induct_upto N using [subst_qprod,subst_unitSign]
  · exact ipra_chain [product_zero _ _,← sign_bit_even _ par_zero,← unit_sign_congr (sum_zero B y)]
  · ipra_step [ih,hi] using [subst_qprod,subst_unitSign]
    exact ipra_chain [product_succ _ _ _,qmul_congr ih (h.allOpen.wk.wk.impE hi),
      ← unit_sign_add _ _,← unit_sign_congr (sum_succ' _ _ _)]

#print axioms unit_sign_cases
#print axioms unit_sign_integer
#print axioms unit_sign_congr
#print axioms product_of_signs

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLaplace
