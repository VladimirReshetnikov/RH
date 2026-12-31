import IPRADerivations.Algebra.QuadraticGramInverse
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseComposition

/-! # Inverse tests on constant columns and on all rows

A constant column of a polynomial matrix is the column of its regular
matrix indexed by the zeroth power in that block. Restricting the full
inverse law to these columns recovers the polynomial test. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.QBody
  (inverseRows subst_inverseRows congr_trans congr_of_eq product_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_columns_iff_inverse_rows (R A : QBody) (a b e : ZT n)
    (P U V x K p : PTm n) (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] Fm.iff (inverseColumns R A a b e P U V x K p)
      (inverseRows (target R) (target A) a b e K (U*phi P) z z) := by
  intro z
  refine .iffI ?_ ?_
  · ipra_enter [g] with [hp,hk]
    unfold inverseRows z
    ipra_enter [hs] with [hp,hk,g] using [frameArgs,phi,subst_pairT,subst_inverseColumns]
    exact inverse_target_row R A _ _ _ _ _ _ _ _ _ _ hp hk hs g
  · ipra_enter [g] with [hp,hk]
    unfold inverseColumns
    ipra_enter [hj] with [hp,hk,g] using [z,frameArgs,phi,subst_pairT,subst_inverseRows]
    ipra_scope j sh Δ
    have h0 : Δ ⊢[PRAAx] lt (j*phi (sh P)+zero) (sh U*phi (sh P)) :=
      Order.mul_add_lt_mul hj (phi_positive hp)
    have col := QBody.inverse_column (target R) (target A) _ _ _ _ _ _ _ _ hk h0 g
    refine .allImpI (congr_trans (congr_of_eq (Order.shift_one_le hk).wk
      (product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_)) col.allImpOpen)
    ipra_scope s sh₂ Δ₂
    have pos : Δ₂ ⊢[PRAAx] le one (sh₂ (sh P)) := (Order.shift_one_le hp).wk
    ipra_enter [hi] with [pos] using [phi,subst_pairT]
    exact source_full A _ _ _ _ _ _ _ pos hi

#print axioms inverse_columns_iff_inverse_rows

end LeanProofs.IPRA.Analysis.CyclotomicFrame
