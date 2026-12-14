import IPRADerivations.Algebra.DividedPowers.CurveHistory
import IPRADerivations.Algebra.DividedPowers.CurvePrefix

/-! # Correctness and uniqueness for the translated curve recurrence

Each update sees only the prefix ending at its input order. So one
can state all the differential equations using a single final table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)
open LeanProofs.IPRA.Foundations.SequenceHistory (history subst_history history_prefix history_initial history_next)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_update_congr (q F R S a b : PTm n) {A B i : PTm n}
    (rows : Γ ⊢[PRAAx] sameThrough A B i) :
    Γ ⊢[PRAAx] curveUpdate q F R S a b A i ≐ curveUpdate q F R S a b B i := by
  have xx := readX_through rows
  have ey := same_through_at rows (le_refl i)
  have X := (readX_at A i).eqTrans ((congrFst (congrFst ey)).eqTrans (readX_at B i).eqSymm)
  have Y := (readY_at A i).eqTrans ((congrSnd (congrFst ey)).eqTrans (readY_at B i).eqSymm)
  have sq := binomial_convolution_congr _ _ _ _ q F R S _ _ _ _ _ xx xx
  have tv := binomial_convolution_congr _ _ _ _ q F R S _ _ _ _ _
    (readT_through rows) (readV_through rows)
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact sum_congr _ _ (scalar_right_congr _ _ _ Y) (mul_pair_congr _ _ _ _ (.eqRefl _) X)
  · exact sum_congr _ _ (sum_congr _ _ (.eqRefl _) (scalar_right_congr _ _ _ sq))
      (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) Y))
  · exact sum_congr _ _ (.eqRefl _) X
  · exact scalar_right_congr _ _ _ tv

def curveEquations (q F R S a b N H : PTm n) :=
  (entry H zero ≐ curveInitial q F R S) ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift H) (succ (var 0)) ≐
      curveUpdate (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift a) (Syn.shift b) (Syn.shift H) (var 0))
omit [Coefficients] in
ipra_subst curveEquations [subst_entry,subst_curveInitial,subst_curveUpdate,Syn.subst_shift,Syn.shift_subst]

theorem curve_equations_at {q F R S a b N H i : PTm n}
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry H (succ i) ≐ curveUpdate q F R S a b H i := by
  have steps := eqs.andE₂
  ipra_elim steps at i with [hi] using [subst_entry,subst_curveUpdate]

theorem curve_history_equations (q F R S a b N : PTm n) :
    Γ ⊢[PRAAx] curveEquations q F R S a b N (curveHistory q F R S a b N) := by
  refine .andI (curve_history_zero _ _ _ _ _ _ _) ?_
  ipra_enter [hi] using [subst_curveHistory]
  refine (curve_history_step _ _ _ _ _ _ _ _ hi).eqTrans (curve_update_congr _ _ _ _ _ _ ?_)
  unfold sameThrough
  ipra_enter [hj] with [hi] using [subst_curveHistory]
  exact history_prefix _ _ _ _ _ _ (le_of_lt hi) hj

theorem curve_unique {q F R S a b N A B : PTm n}
    (ha : Γ ⊢[PRAAx] curveEquations q F R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q F R S a b N B) :
    Γ ⊢[PRAAx] sameThrough A B N := by
  refine same_through_induct _ _ _ (ha.andE₁.eqTrans hb.andE₁.eqSymm) ?_
  ipra_enter [hi,ih] with [ha,hb] using [subst_curveEquations,Foundations.SequencePrefix.subst_sameThrough]
  exact (curve_equations_at ha hi).eqTrans
    ((curve_update_congr _ _ _ _ _ _ ih).eqTrans (curve_equations_at hb hi).eqSymm)

#print axioms curve_update_congr
#print axioms curve_equations_at
#print axioms curve_history_equations
#print axioms curve_unique

end LeanProofs.IPRA.Algebra.DividedPowers
