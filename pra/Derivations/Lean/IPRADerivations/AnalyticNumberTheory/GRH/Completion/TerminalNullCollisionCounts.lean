import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedSavingSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidueSum

/-! # Marked and surviving class-one sites

The two counts use the same mark table. Every marked class-one site
therefore lowers the collision allowance by one site. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceEvaluation (apply_entry_at)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open ReducedResidues (sum_labels label_bit subst_labels)
open TerminalNullChoice (mask_partition)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem count_partition (q D M : PTm k) :
    Γ ⊢[PRAAx] markedCount q D M + liveCount q D M ≐
      ap2 (sumF ClassOneCount.body) D (pairT q D) := by
  have units := sum_labels (Γ := Γ) ClassOneCount.body D (pairT q D) (by
    ipra_enter [_hi,off] using [subst_gcd]
    ipra_rw [ClassOneCount.body_at]
    exact mul_eq_zero_of_left off)
  refine Prf.eqTrans ?_ units
  unfold markedCount liveCount
  ipra_sum_lin on (phi D) [hs] using [subst_labels,phi]
  ipra_rw [marked_at,live_at,apply_entry_at,ClassOneCount.body_at]
  exact (mask_partition _ _ _).eqTrans
    ((congrMul (label_bit _ _ hs) (.eqRefl _)).eqTrans (one_mul _)).eqSymm

theorem count_partition_le (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q) :
    Γ ⊢[PRAAx] le (markedCount q D M + liveCount q D M) c :=
  le_congr (count_partition q D M).eqSymm (.eqRefl _) (ClassOneCount.class_count_le q D c hq read)

theorem live_count_le (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q) :
    Γ ⊢[PRAAx] le (liveCount q D M) (monus c (markedCount q D M)) := by
  have total := count_partition_le q D M c hq read
  ipra_le sl total + sl (Common.le_add_monus c (markedCount q D M))

theorem count_partition_exact (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q)
    (units : Γ ⊢[PRAAx] .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift D) ≐ one)) :
    Γ ⊢[PRAAx] markedCount q D M + liveCount q D M ≐ c :=
  (count_partition q D M).eqTrans (ClassOneCount.count q D c hq read units)

#print axioms count_partition
#print axioms count_partition_le
#print axioms live_count_le
#print axioms count_partition_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
