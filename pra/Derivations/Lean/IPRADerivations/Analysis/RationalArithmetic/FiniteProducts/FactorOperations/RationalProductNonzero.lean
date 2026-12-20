import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Core.InductTactics

/-! # Nonvanishing of finite rational products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProductBounds

open_ipra
open RationalPrimeValuation (nonzero subst_nonzero nonzero_one nonzero_multiply)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_product (f : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonzero (product f N x) := by
  ipra_induct_upto N (le_QF _ _) using [subst_nonzero,subst_product]
  · ipra_rw [product_zero] using [subst_nonzero]
    exact nonzero_one
  · ipra_step [ih,hi] using [subst_nonzero,subst_product]
    ipra_rw [product_succ] using [subst_nonzero]
    exact nonzero_multiply ih (h.allOpen.wk2.impE hi)

#print axioms nonzero_product

end LeanProofs.IPRA.Analysis.RationalProductBounds
