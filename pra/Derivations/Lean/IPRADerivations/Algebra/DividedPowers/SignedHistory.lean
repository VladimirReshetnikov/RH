import IPRADerivations.Algebra.DividedPowers.SignedConvolution
import IPRADerivations.Algebra.DividedPowers.CurveHistory
import IPRADerivations.Algebra.DividedPowers.CurvePrefix

/-! # Integer derivatives for the second-order theta system

For a natural forcing term b and signed coefficient C compute
X′ = U, U′ = b + 6X² + CX,
V′ = X and T′ = −VT. The second slot of each row now stores U.
The convolution at order i uses only the history ending at i. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequenceHistory (history subst_history history_prefix history_initial history_next)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerUpdate (b : ℕ) (C H i : PTm n) :=
  curveRow (inst2 readY i H)
    (pairPlus
      (pairPlus (pairScale (num b) (pairT (eqb i zero) zero))
        (pairScale (num 6) (pairConvolution readX readX H H i)))
      (pairTimes C (inst2 readX i H)))
    (inst2 readX i H)
    (pairFlip (pairConvolution readV readT H H i))
ipra_subst integerUpdate [subst_curveRow,subst_pairPlus,subst_pairScale,subst_pairFlip,
  subst_pairConvolution,subst_pairTimes,subst_inst2,eqb,PTm.subst_num,num]

def integerStart : PTm 1 :=
  curveRow (pairT zero zero) (pairT zero zero) (pairT zero zero) (pairT one zero)

def integerStep (b : ℕ) : PTm 3 := integerUpdate b (var 2) (var 1) (var 0)

def integerHistory (b : ℕ) (C d : PTm n) := history integerStart (integerStep b) d C
ipra_subst integerHistory [subst_history]

theorem integer_history_zero (b : ℕ) (C d : PTm n) :
    Γ ⊢[PRAAx] entry (integerHistory b C d) zero ≐
      curveRow (pairT zero zero) (pairT zero zero) (pairT zero zero) (pairT one zero) := by
  refine (history_initial integerStart (integerStep b) d C).eqTrans ?_
  ipra_eval [inst1,integerStart,subst_curveRow]

theorem integer_history_step (b : ℕ) (C d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (integerHistory b C d) (succ i) ≐ integerUpdate b C (integerHistory b C i) i := by
  refine (history_next integerStart (integerStep b) _ _ _ hi).eqTrans ?_
  ipra_eval [integerStep,subst_integerUpdate]

theorem integer_history_prefix (b : ℕ) (C d i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] sameThrough (integerHistory b C i) (integerHistory b C d) i := by
  unfold sameThrough
  ipra_enter [hj] with [hi] using [subst_integerHistory]
  exact history_prefix _ _ _ _ _ _ hi hj

#print axioms integer_history_zero
#print axioms integer_history_step
#print axioms integer_history_prefix

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
