import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInversePower
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerAdjoint

/-! # Multiplying inverse columns in the cyclotomic trace pairing

For the matrices Mᵢ of multiplication by Zⁱ, the matrix D whose
k-th column is Z⁻ᵏ, and the trace matrix R, the entries of R Mᵢ
at (j,k) agree with those of R Mⱼ D at (i,k). Thus arbitrary
coefficients can be applied on the right of either matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (traceKernel)
open LeanProofs.IPRA.QBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_exchange (P h i k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (powerMatrix.cell h k (pairT i P))
      (powerMatrix.cell h i (pairT k P)) := by
  refine qt_trans (power_matrix_at P i h k) (qt_trans ?_ (qt_symm (power_matrix_at P k h i)))
  refine .andI ?_ (ZT.eq_refl _)
  ipra_rw [add_comm i k] using [ZT.subst_eq,subst_coefficient]
  exact ZT.eq_refl _

theorem trace_inverse_column (a b : ZT n) (P i j k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (product (integerMatrix traceKernel) powerMatrix a b (phi P) j k P (pairT i P))
      (product (integerMatrix traceKernel) (powerMatrix.mul inversePowers) a b (phi P)
        i k P (mulArgs a b (phi P) (pairT j P) P)) := by
  refine qt_trans (product_right _ _ powerMatrix a b _ _ _ i _ _ (pairT k P) ?_)
    (qt_trans (trace_power_reciprocal a b P k i j hp hi hj (le_trans (le_of_lt hk) (phi_le_self P)))
      (product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_))
  · ipra_enter [_hh] using [subst_pairT]
    exact power_exchange _ _ _ _
  · ipra_enter [hh] with [hp] using [mulArgs,subst_args,subst_pairT,phi,liftZ]
    ipra_scope h sh Δ
    exact qt_trans (power_matrix_at (sh P) (monus (sh P) (sh k)) h (sh j))
      (qt_symm (qt_trans (mul_at _ _ _ _ _ _ _ _ _)
        (inverse_shift (liftZ a) (liftZ b) (sh P) h (sh k) (sh j) hp hh)))

theorem trace_inverse_action (W : QBody) (a b : ZT n) (P i j s y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (twoSided (integerMatrix traceKernel) powerMatrix W a b (phi P) (phi P) j s P (pairT i P) y)
      (twoSided (integerMatrix traceKernel) (powerMatrix.mul inversePowers) W a b (phi P) (phi P)
        i s P (mulArgs a b (phi P) (pairT j P) P) y) := by
  refine qt_trans (product_assoc _ _ _ _ _ _ _ _ _ _ _ _)
    (qt_trans (product_left _ _ _ _ _ _ _ _ _ _ _ _ ?_) (qt_symm (product_assoc _ _ _ _ _ _ _ _ _ _ _ _)))
  ipra_enter [hk] with [hp,hi,hj] using [mulArgs,subst_args,subst_pairT,phi,liftZ]
  ipra_scope k sh Δ
  exact qt_trans (mul_at _ _ _ _ _ _ _ _ _)
    (qt_trans (trace_inverse_column (liftZ a) (liftZ b) (sh P) (sh i) (sh j) k hp hi hj hk)
      (qt_symm (mul_at _ _ _ _ _ _ _ _ _)))

#print axioms power_exchange
#print axioms trace_inverse_column
#print axioms trace_inverse_action

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
