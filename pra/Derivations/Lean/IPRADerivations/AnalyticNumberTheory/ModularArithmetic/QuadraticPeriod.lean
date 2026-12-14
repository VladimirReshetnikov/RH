import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.OrderTactics

/-! # Small positive representatives modulo the quadratic period

For p ≥ 2 the least positive representative of p+1 modulo p²−1
is p+1 itself. Subtracting one before taking remainders includes
the equality p+1 = p²−1 at p = 2.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_residue_gap (m a j : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j a) :
    Γ ⊢[PRAAx] neg (rem j m ≐ rem (succ a) m) := by
  have pos := Common.pos_of_one_le (le_trans (le_trans hj hd) (le_of_lt ha))
  have h := Common.pos_of_one_le hj
  have small := lt_of_lt_of_le (Common.pred_lt h) hd
  have gap : Γ ⊢[PRAAx] neg (rem (pred j) m ≐ rem a m) := by
    have l := (Division.div_mod_of_lt pos (lt_of_lt_of_le small (le_of_lt ha))).andE₂
    have r := (Division.div_mod_of_lt pos ha).andE₂
    exact Common.ne_of_lt (lt_congr l.eqSymm r.eqSymm small)
  refine .impI (gap.wk.impE (rem_of_balanced_add pos.wk ?_ ?_ (.eqRefl (rem one m)) .hyp0))
  · exact (succ_eq_add_one _).eqSymm.eqTrans h.wk.eqSymm
  · exact (succ_eq_add_one _).eqSymm

theorem quadratic_period_gap (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j p) :
    let m := pred (pw p two)
    Γ ⊢[PRAAx] neg (rem j m ≐ rem (succ p) m) := by
  refine positive_residue_gap _ _ _ ?_ hj hd
  have high := Common.pos_pw (Common.pos_of_two_le hp) two
  ipra_le! with [hp, high, Common.pw_two (Γ := Γ) p]

#print axioms positive_residue_gap
#print axioms quadratic_period_gap

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
