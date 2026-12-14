import IPRADerivations.Algebra.DividedPowers.CurveRows
import IPRADerivations.Foundations.SequencePrefix

/-! Restrict each projection of a row sequence to a common prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem readX_through {A B m : PTm n} (rows : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 readX (var 0) (Syn.shift A) ≐ inst2 readX (var 0) (Syn.shift B)) := by
  ipra_enter [hi] with [rows] using [Foundations.SequencePrefix.subst_sameThrough]
  refine (readX_at _ _).eqTrans (Prf.eqTrans ?_ (readX_at _ _).eqSymm)
  exact congrFst (congrFst (same_through_at rows hi))

theorem readY_through {A B m : PTm n} (rows : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 readY (var 0) (Syn.shift A) ≐ inst2 readY (var 0) (Syn.shift B)) := by
  ipra_enter [hi] with [rows] using [Foundations.SequencePrefix.subst_sameThrough]
  refine (readY_at _ _).eqTrans (Prf.eqTrans ?_ (readY_at _ _).eqSymm)
  exact congrSnd (congrFst (same_through_at rows hi))

theorem readV_through {A B m : PTm n} (rows : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 readV (var 0) (Syn.shift A) ≐ inst2 readV (var 0) (Syn.shift B)) := by
  ipra_enter [hi] with [rows] using [Foundations.SequencePrefix.subst_sameThrough]
  refine (readV_at _ _).eqTrans (Prf.eqTrans ?_ (readV_at _ _).eqSymm)
  exact congrFst (congrSnd (same_through_at rows hi))

theorem readT_through {A B m : PTm n} (rows : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 readT (var 0) (Syn.shift A) ≐ inst2 readT (var 0) (Syn.shift B)) := by
  ipra_enter [hi] with [rows] using [Foundations.SequencePrefix.subst_sameThrough]
  refine (readT_at _ _).eqTrans (Prf.eqTrans ?_ (readT_at _ _).eqSymm)
  exact congrSnd (congrSnd (same_through_at rows hi))

#print axioms readX_through
#print axioms readY_through
#print axioms readV_through
#print axioms readT_through

end LeanProofs.IPRA.Algebra.DividedPowers
