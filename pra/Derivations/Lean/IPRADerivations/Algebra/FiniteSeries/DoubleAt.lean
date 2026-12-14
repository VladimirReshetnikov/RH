import IPRADerivations.Algebra.FiniteSeries.DoubleBelow
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff

/-! # A single exceptional coefficient at the order of a series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def doubleAt (q F N E W b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ((var 0 ≐ Syn.shift b ⟶ entry (jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N)
      (Syn.shift E) (Syn.shift E)) (var 0) ≐
        entry (Syn.shift W) (var 0)) ⋏
      (neg (var 0 ≐ Syn.shift b) ⟶ entry (Syn.shift E) (var 0) ≐ entry (Syn.shift W) (var 0))))
omit [Coefficients] in
ipra_subst doubleAt [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_jetAdd]

theorem double_at_entry (q F N E W b i : PTm n)
    (h : Γ ⊢[PRAAx] doubleAt q F N E W b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] (i ≐ b ⟶ entry (jetAdd q F N E E) i ≐ entry W i) ⋏
      (neg (i ≐ b) ⟶ entry E i ≐ entry W i) := by
  ipra_elim h at i with [hi] using [doubleAt,subst_entry,subst_jetAdd]


theorem double_at_leading (q F N E W b : PTm n)
    (h : Γ ⊢[PRAAx] doubleAt q F N E W b) (ord : Γ ⊢[PRAAx] jetVanish q F N W b) :
    Γ ⊢[PRAAx] doubleBelow q F N E W (succ b) := by
  unfold doubleBelow
  ipra_enter [hi] with [h,ord] using [subst_doubleAt,subst_jetVanish,subst_jetAdd,subst_entry]
  have row := double_at_entry _ _ _ _ _ _ _ h hi
  refine Prf.andI ?_ ?_
  · ipra_enter [low] with [row,ord,hi]
    ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ low)) as [less,eq] with [row,ord,hi]
    · have same := row.andE₂.impE (Common.ne_of_lt less)
      have z := jet_vanish_at _ _ _ _ _ _ ord hi less
      have e := same.eqTrans z
      exact (jet_add_at _ _ _ _ _ _ hi).eqTrans ((sum_congr _ _ e e).eqTrans
        ((empty_add_empty _ _).eqTrans z.eqSymm))
    · exact row.andE₁.impE eq
  · ipra_enter [high] with [row]
    exact row.andE₂.impE (.impI ((Common.ne_of_lt high).wk.impE (.eqSymm .hyp0)))

#print axioms subst_doubleAt
#print axioms double_at_entry
#print axioms double_at_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
