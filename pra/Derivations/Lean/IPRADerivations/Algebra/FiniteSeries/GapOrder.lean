import IPRADerivations.Algebra.FiniteSeries.DiagonalHead
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! Every gap pairs two positive powers. Consequently the gap sums
and the diagonal tail have order at least twice the input order,
including when the coefficient modulus has repeated prime factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_vanish_positive_power (q F R S N A a k : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetPower q F R S N A k) a :=
  jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_power q F R S N A a k hA)
    (le_congr (Common.mul_one_right a) (.eqRefl _) (mul_le_mul_left a hk))

theorem gap_power_order (q F R S N A p e j a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (gapPower q F R S N A p e j) (a+a) :=
  jet_vanish_positive_power _ _ _ _ _ _ _ _ (pw_one_le hp j)
    (jet_vanish_mul _ _ _ _ _ _ _ _ _
      (jet_vanish_positive_power q F R S N A a _ (pw_one_le hp e) hA) hA)

theorem gap_row_order (q F R S N A p k T j a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (gapRow q F R S N A p k T j) (a+a) := by
  unfold gapRow
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp,hA] using [subst_jetVanish,subst_lacunaryData]
  ipra_rw [gap_at] using [subst_jetVanish]
  exact gap_power_order _ _ _ _ _ _ _ _ _ _ hp hA

theorem gap_rows_order (q F R S N A p k T a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (gapRows q F R S N A p k T) (a+a) := by
  unfold gapRows
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp,hA] using [subst_jetVanish,subst_lacunaryData]
  ipra_rw [gap_rows_at] using [subst_jetVanish]
  exact gap_row_order _ _ _ _ _ _ _ _ _ _ _ hp hA

theorem diagonal_row_order (q F R S N A p T j a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (diagonalRow q F R S N A p T j) (a+a) := by
  have gap := gap_row_order q F R S N A p one T j a hp hA
  exact jet_vanish_add _ _ _ _ _ _ (gap_power_order q F R S N A p zero j a hp hA)
    (jet_vanish_add _ _ _ _ _ _ gap gap)

theorem diagonal_rows_order (q F R S N A p T a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (diagonalRows q F R S N A p T) (a+a) := by
  unfold diagonalRows
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp,hA] using [subst_jetVanish,subst_lacunaryData]
  ipra_rw [diagonal_rows_at] using [subst_jetVanish]
  exact diagonal_row_order _ _ _ _ _ _ _ _ _ _ hp hA

theorem diagonal_tail_order (q F R S N A p t a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (diagonalTail q F R S N A p t) (a+a) := by
  unfold diagonalTail
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp,hA] using [subst_jetVanish,subst_lacunaryData]
  ipra_rw [inst2_offB_pair,diagonal_rows_at] using [subst_jetVanish]
  exact diagonal_row_order _ _ _ _ _ _ _ _ _ _ hp hA

#print axioms jet_vanish_positive_power
#print axioms gap_power_order
#print axioms gap_row_order
#print axioms gap_rows_order
#print axioms diagonal_row_order
#print axioms diagonal_rows_order
#print axioms diagonal_tail_order

end LeanProofs.IPRA.Algebra.FiniteSeries
