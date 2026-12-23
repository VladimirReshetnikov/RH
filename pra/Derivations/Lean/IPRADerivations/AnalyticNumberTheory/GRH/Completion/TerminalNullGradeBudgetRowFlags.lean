import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivot
import IPRADerivations.Core.Pigeonhole

/-! # Read a separate set of selected indices at each marked site

Zero means the site is unmarked. A positive entry carries the length
and the list. Multiplicities can be used as flags because the charge
only tests whether the flag is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Pigeonhole (cnt)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry map_at)
open TerminalNullChoice (marked subst_marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCode (J r : PTm n) := succ (pairT r J)
def rowFlag (m i : PTm n) :=
  marked m * cnt weightBody (fstT (pred m)) i (sndT (pred m))

ipra_subst rowCode
ipra_subst rowFlag [cnt]

theorem row_absent (i : PTm n) : Γ ⊢[PRAAx] rowFlag zero i ≐ zero := by
  unfold rowFlag marked
  ipra_rw [eqb_of_eq (.eqRefl zero),monus_self,zero_mul]

theorem row_present (J r i : PTm n) :
    Γ ⊢[PRAAx] rowFlag (rowCode J r) i ≐ cnt weightBody r i J := by
  have nz := OrderTactics.ne_zero_of_one_le (Γ := Γ) (Common.one_le_succ (pairT r J))
  unfold rowFlag rowCode marked
  ipra_rw [eqb_of_ne nz,monus_zero,one_mul,pred_succ,fst_pair,snd_pair] using [cnt,subst_ap3]

def flagBodyAtRow : PTm 2 := rowFlag (var 0) (var 1)
def flagColumnBody : PTm 2 := applyEntry flagBodyAtRow

def flagColumn (M Q i : PTm n) := sequence flagColumnBody Q (pairT M i)

ipra_subst flagColumn

theorem flag_column_at (M Q i s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (flagColumn M Q i) s ≐ rowFlag (entry M s) i := by
  refine (map_at flagBodyAtRow M i s Q hs).eqTrans ?_
  ipra_eval [flagBodyAtRow,subst_rowFlag]

/-- The same incidence computation works on a single column of flags.
Both ends can therefore use the same row without identifying the flag
with the row number. -/
theorem flag_ends (a : FamilyNetwork n) (s u i : PTm n)
    (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hu : Γ ⊢[PRAAx] lt u a.r) :
    let t := partner a u s
    let R := envelope (flagColumn a.marks a.Q i) a.forward a.inverse a.Q a.r
    Γ ⊢[PRAAx] lt t a.Q ⋏
      le (marked (rowFlag (entry a.marks t) i)) (marked (entry R s)) ⋏
      le (marked (rowFlag (entry a.marks s) i)) (marked (entry R t)) := by
  let c := {a with marks := flagColumn a.marks a.Q i}
  have h := both_ends c s u perm hs hu
  exact .andI h.andE₁ (.andI
    (le_congr (by ipra_rw [flag_column_at _ _ _ _ h.andE₁] using [subst_marked])
      (.eqRefl _) h.andE₂.andE₁)
    (le_congr (by ipra_rw [flag_column_at _ _ _ _ hs] using [subst_marked])
      (.eqRefl _) h.andE₂.andE₂))

#print axioms row_absent
#print axioms row_present
#print axioms flag_column_at
#print axioms flag_ends

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
