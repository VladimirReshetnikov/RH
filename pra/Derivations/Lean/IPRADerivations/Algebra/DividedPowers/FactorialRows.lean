import IPRADerivations.Algebra.DividedPowers.CurveRows
import IPRADerivations.Algebra.FiniteSeries.FactorialConvolution

/-! Change coordinates on a table, multiplying row i by i!. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Analysis.Products (fact)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRow (q F c H i : PTm n) :=
  curveRow (coeffScale q F c (inst2 readX i H)) (coeffScale q F c (inst2 readY i H))
    (coeffScale q F c (inst2 readV i H)) (coeffScale q F c (inst2 readT i H))
omit [Coefficients] in
ipra_subst scaledRow [subst_curveRow,subst_coeffScale,subst_inst2]

def factorialBody : PTm 2 :=
  let p := fstT (var 1)
  scaledRow (fstT p) (sndT p) (fact (var 0)) (sndT (var 1)) (var 0)

def factorialRows (q F N H : PTm n) :=
  sequence factorialBody (succ N) (pairT (pairT q F) H)
omit [Coefficients] in
ipra_subst factorialRows [subst_sequence]

theorem factorial_row_at (q F N H i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (factorialRows q F N H) i ≐ scaledRow q F (fact i) H i := by
  refine (sequence_decode factorialBody (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [factorialBody,subst_scaledRow,fact]

theorem factorial_X_through (q F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 readX (var 0) (Syn.shift H)) ≐
        inst2 readX (var 0) (Syn.shift (factorialRows q F N H))) := by
  ipra_enter [hi] with [hm] using [subst_factorialRows]
  exact (readX_row (factorial_row_at _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem factorial_V_through (q F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 readV (var 0) (Syn.shift H)) ≐
        inst2 readV (var 0) (Syn.shift (factorialRows q F N H))) := by
  ipra_enter [hi] with [hm] using [subst_factorialRows]
  exact (readV_row (factorial_row_at _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem factorial_T_through (q F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 readT (var 0) (Syn.shift H)) ≐
        inst2 readT (var 0) (Syn.shift (factorialRows q F N H))) := by
  ipra_enter [hi] with [hm] using [subst_factorialRows]
  exact (readT_row (factorial_row_at _ _ _ _ _ (le_trans hi hm))).eqSymm

#print axioms factorial_row_at
#print axioms factorial_X_through
#print axioms factorial_V_through
#print axioms factorial_T_through

end LeanProofs.IPRA.Algebra.DividedPowers
