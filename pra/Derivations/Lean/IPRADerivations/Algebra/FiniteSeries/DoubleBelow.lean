import IPRADerivations.Algebra.FiniteSeries.UpperBound
import IPRADerivations.Algebra.FiniteSeries.ActionAdd

/-! # Inverting a factor of two on a leading range of coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- E contributes twice below b and once from b onwards. -/
def doubleBelow (q F N E W b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ((lt (var 0) (Syn.shift b) ⟶ entry (jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N)
      (Syn.shift E) (Syn.shift E)) (var 0) ≐
        entry (Syn.shift W) (var 0)) ⋏
      (le (Syn.shift b) (var 0) ⟶ entry (Syn.shift E) (var 0) ≐ entry (Syn.shift W) (var 0))))
omit [Coefficients] in
ipra_subst doubleBelow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_jetAdd]

theorem double_below_at (q F N E W b i : PTm n)
    (h : Γ ⊢[PRAAx] doubleBelow q F N E W b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] (lt i b ⟶ entry (jetAdd q F N E E) i ≐ entry W i) ⋏
      (le b i ⟶ entry E i ≐ entry W i) := by
  ipra_elim h at i with [hi] using [doubleBelow,subst_entry,subst_jetAdd]

/-- If X is the leading part of W and h undoes doubling on E,
then adding hX back to E recovers W. -/
theorem double_below_entry (q F N E W X h b i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (eqn : Γ ⊢[PRAAx] doubleBelow q F N E W b)
    (low : Γ ⊢[PRAAx] lt i b ⟶ entry W i ≐ entry X i)
    (top : Γ ⊢[PRAAx] jetBound q F N X b)
    (back : Γ ⊢[PRAAx] jetScale q F N h (jetAdd q F N E E) ≐ E)
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) E ≐ E) :
    Γ ⊢[PRAAx] entry (jetAdd q F N (jetScale q F N h X) E) i ≐ entry W i := by
  have row := double_below_at _ _ _ _ _ _ _ eqn hi
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (sum_congr _ _ (jet_scale_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  ipra_cases (lt_or_le i b) as [early,late] with [hi,row,low,top,back,norm]
  · have twice := row.andE₁.impE early
    have same := (scalar_right_congr q F h (twice.eqTrans (low.impE early)).eqSymm).eqTrans
      ((jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr back (.eqRefl i)))
    exact (sum_congr _ _ same (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqSymm.eqTrans twice)
  · have none := (scalar_right_congr q F h (jet_bound_at _ _ _ _ _ _ top hi late)).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm)
    exact (sum_congr _ _ none (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqSymm.eqTrans
      ((entry_congr norm (.eqRefl i)).eqTrans (row.andE₂.impE late)))

#print axioms subst_doubleBelow
#print axioms double_below_at
#print axioms double_below_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
