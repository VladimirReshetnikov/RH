import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Foundations.ChineseRemainder

/-! # Project a first derivative equation to a residue class

The step (i+1)Y[i+1] = p B[i] for a derivative shifts the
selected residue class by one. No scalar needs to be cancelled. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ChineseRemainder
  (rem_eq_of_eq eq_add_quo_of_rem_eq rem_of_balanced_add)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_step (q F N m a p Y B i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i N)
    (row : Γ ⊢[PRAAx] coeffScale q F (succ i) (entry Y (succ i)) ≐ coeffScale q F p (entry B i)) :
    Γ ⊢[PRAAx] coeffScale q F (succ i) (entry (congruencePart q F (succ N) m (succ a) Y) (succ i)) ≐
      coeffScale q F p (entry (congruencePart q F (succ N) m a B) i) := by
  have pos := Common.pos_of_one_le hm
  have next : Γ ⊢[PRAAx] lt (succ i) (succ N) := Common.succ_le_succ hi
  have live := lt_of_lt_of_le hi (le_succ_self N)
  ipra_cases (eq_or_ne (rem i m) (rem a m)) as [hit,miss] with [row,pos,next,live]
  · have hit' : (rem i m ≐ rem a m) :: Γ ⊢[PRAAx] rem (succ i) m ≐ rem (succ a) m := by
      refine rem_eq_of_eq pos (k₁ := quo a m) (k₂ := quo i m) ?_
      ipra_lc natEq (eq_add_quo_of_rem_eq pos hit)
    refine (scalar_right_congr _ _ _ (congruence_part_keep _ _ _ _ _ _ _ next hit')).eqTrans ?_
    exact row.eqTrans (scalar_right_congr _ _ _ (congruence_part_keep _ _ _ _ _ _ _ live hit).eqSymm)
  · have miss' : _ ⊢[PRAAx] neg (rem (succ i) m ≐ rem (succ a) m) :=
      .impI (miss.wk.impE (rem_of_balanced_add pos.wk (succ_eq_add_one i).eqSymm
        (succ_eq_add_one a).eqSymm (.eqRefl _) .hyp0))
    refine (scalar_right_congr _ _ _ (congruence_part_drop _ _ _ _ _ _ _ next miss')).eqTrans ?_
    exact (scalar_zero_vec _ _ _).eqTrans ((scalar_right_congr _ _ _
      (congruence_part_drop _ _ _ _ _ _ _ live miss)).eqTrans (scalar_zero_vec _ _ _)).eqSymm

#print axioms congruence_part_step

end LeanProofs.IPRA.Algebra.FiniteSeries
