import IPRADerivations.Algebra.FiniteSeries.Triangles

/-! # Comparing triangular sums on their finite set of diagonals

For weights defined by quotients, no identities are needed outside
the range of the triangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalsThrough (f g : PTm 2) (q F x y m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    diagonalSum f (Syn.shift q) (Syn.shift F) (Syn.shift x) (var 0) ≐
    diagonalSum g (Syn.shift q) (Syn.shift F) (Syn.shift y) (var 0))
omit [Coefficients] in
ipra_subst diagonalsThrough [subst_diagonalSum,Syn.subst_shift,Syn.shift_subst]

theorem triangle_by_diagonal_upto (f g : PTm 2) (q F x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] diagonalsThrough f g q F x y m) :
    Γ ⊢[PRAAx] triangle f q F x m ≐ triangle g q F y m := by
  ipra_induct_upto m using [subst_triangle]
  · ipra_specialize h at zero as e using [diagonalsThrough,subst_diagonalSum]
    exact (triangle_zero_general f _ _ _ hq).eqTrans
      ((e.impE (zero_le _)).eqTrans (triangle_zero_general g _ _ _ hq).eqSymm)
  · ipra_step [ih,hi] with [hq,h] using [subst_triangle,subst_diagonalsThrough]
    ipra_scope i sh Δ
    ipra_specialize h at (succ i) as e using [diagonalsThrough,subst_diagonalSum]
    exact (triangle_succ_general f _ _ _ _ hq).eqTrans
      ((sum_congr _ _ ih (e.impE hi)).eqTrans (triangle_succ_general g _ _ _ _ hq).eqSymm)

#print axioms subst_diagonalsThrough
#print axioms triangle_by_diagonal_upto

end LeanProofs.IPRA.Algebra.FiniteSeries
