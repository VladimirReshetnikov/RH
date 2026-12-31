import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumTactics

/-! # A common denominator for a finite family of square matrices

Take the product over all indices through D, so the same denominator
works for any subset of the family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixDenominator

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (F : PTm 2) : PTm 2 :=
  clear (inst2 F (var 0) (sndT (var 1))) (fstT (var 1)) (fstT (var 1))

private theorem factor_at (F : PTm 2) (m x p : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor F) p (pairT m x) ≐ clear (inst2 F p x) m m := by
  ipra_eval! [factor,subst_clear,subst_inst2]

def family (F : PTm 2) (m D x : PTm n) := ap2 (prodF (factor F)) (succ D) (pairT m x)

ipra_subst family

theorem family_positive (F : PTm 2) (m D x : PTm n) :
    Γ ⊢[PRAAx] le one (family F m D x) := by
  unfold family
  ipra_prod_pos [_hp] using [subst_pairT]
  exact le_congr (.eqRefl _) (factor_at F _ _ _).eqSymm (positive _ _ _)

theorem family_dvd (F : PTm 2) (m D x p : PTm n) (hp : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] dvd (clear (inst2 F p x) m m) (family F m D x) :=
  dvd_congr_left (factor_at F m x p) (dvd_prod_at (factor F) (x := pairT m x) (Order.lt_succ_of_le hp))

#print axioms subst_family
#print axioms family_positive
#print axioms family_dvd

end LeanProofs.IPRA.Analysis.RationalMatrixDenominator
